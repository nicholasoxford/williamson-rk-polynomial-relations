import Elimination
namespace Williamson.Certificate

def links (r : Row) (is : List Nat) : Links := (r.map Prod.fst).zip is
def extend (t : Table) : Row → List (List Nat) → Option Row
  | r, [] => some r
  | r, (u::us)::xs =>
    let l := links r us
    if linkOK t (kids t u) r l then extend t (linear l) xs else none
  | _, _ => none

theorem extend_ok (t : Table) (r : Row) (xs : List (List Nat)) (v : Row)
    (hr : holds t r) (h : extend t r xs = some v) : holds t v := by
  induction xs generalizing r with
  | nil => simp [extend] at h; subst v; exact hr
  | cons a xs ih =>
    cases a with
    | nil => simp [extend] at h
    | cons u us =>
      simp only [extend] at h
      split at h
      · rename_i hl; exact ih _ (valid_lift hl hr) h
      · cases h

def make (t : Table) (p : Pattern Nat) (xs : List (List Nat)) : Row :=
  if okTriple t p then (extend t (base p) xs).getD [] else []

theorem make_ok (t : Table) (p : Pattern Nat) (xs) : holds t (make t p xs) := by
  unfold make
  split
  · rename_i h
    cases he : extend t (base p) xs with
    | none => intro cs; rfl
    | some r => exact extend_ok t _ _ _ (valid_base h) he
  · intro cs; rfl

def lines (s : String) := s.trim.splitOn "\n"
def ints (s : String) := (s.splitOn " ").map fun i => i.toInt?.getD 0
def nats (s : String) := (ints s).map Int.toNat
def rowInfo (s : String) : Pattern Nat × List (List Nat) :=
  let a := (s.splitOn ";").map nats
  let l := a.headD []
  let f := fun (j : Nat) => l[j]?.getD 0
  (⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14⟩,a.tail)

def pairs : List Int → Links
  | a::i::l => (a,i.toNat)::pairs l
  | _ => []

def parseStep (s : String) : Step :=
  match ints s with
  | i::a::l => ⟨i.toNat,a,pairs l⟩
  | _ => ⟨0,0,[]⟩

def table : Table := ((lines (include_str "data/children.txt")).map fun s => (nats s).tail).toArray
def retained := nats (include_str "data/keep.txt").trim
def steps := (lines (include_str "data/steps.txt")).map parseStep
def raw := (lines (include_str "data/raw.txt")).map rowInfo
def checkedRows (t : Table) := (raw.map fun p => make t p.1 p.2).toArray

theorem rows_ok (t : Table) (cs : List (ℝ × ℝ)) :
    ∀ r ∈ checkedRows t, ev (run (force t) cs).z r = 0 := by
  intro r hr
  simp only [checkedRows, List.mem_toArray, List.mem_map] at hr
  obtain ⟨p, _, rfl⟩ := hr
  exact make_ok t _ _ cs

/-- At each index store vertex count and tree factorial. -/
def metadata (t : Table) : Array (Nat × Nat) :=
  t.foldl (fun a m =>
    let prev := m.map (fun i => a[i]?.getD (0,0))
    let d := 1 + (prev.map Prod.fst).sum
    a.push (d, d * (prev.map Prod.snd).prod)) #[]

def exactQ (i : Nat) : ℚ := 1 / (((metadata table)[i]?.getD (0,0)).2 : ℚ)
noncomputable def exactR (i : Nat) : ℝ := (exactQ i : ℝ)
def keep (n : Nat) := retained.filter fun j => j < n
def plan (n : Nat) := steps.filter fun s => s.pivot < n

def validator (n r : Nat) :=
  (keep n).length == r && (keep n).eraseDups.length == r &&
  (plan n).length == n-r && verify (checkedRows table) n (keep n) (plan n)

def targetsOK := (checkedRows table).toList.all fun row => decide (ev exactQ row = 0)

theorem recovers (ht : targetsOK) {n r : Nat} (hv : validator n r)
    (cs : List (ℝ × ℝ)) :
    (∀ j ∈ keep n, (run (force table) cs).z j = exactR j) ↔
    (∀ j < n, (run (force table) cs).z j = exactR j) := by
  have hw : ∀ row ∈ checkedRows table, ev exactR row = 0 := by
    intro row hr
    have h1 : ev exactQ row = 0 := of_decide_eq_true (List.all_eq_true.mp ht row (by simpa using hr))
    change ev (fun j => (exactQ j : ℝ)) row = 0
    rw [← cast_ev,h1,Rat.cast_zero]
  constructor
  · intro h
    simp only [validator,Bool.and_eq_true] at hv
    exact recover n (rows_ok table cs) hw (plan n) (keep n) h hv.2
  · intro h j hj
    exact h j (by simpa using (List.mem_filter.mp hj).2)
end Williamson.Certificate
