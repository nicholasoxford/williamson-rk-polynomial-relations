import Polynomials
import Mathlib.Data.List.Sort

/-! Closure under adjoining children. The input datatype allows arbitrary
child order. Only pairs of table rows are needed for the induction. -/
namespace Williamson.Certificate.Enumeration
set_option maxHeartbeats 2500000

def vertices : Tree → Nat
  | .node ts => 1 + (ts.map vertices).sum
def factorial : Tree → Nat
  | .node ts => vertices (.node ts) * (ts.map factorial).prod

def stats := metadata table
def wt (i : Nat) := (stats[i]?.getD (0,0)).1
def fac (i : Nat) := (stats[i]?.getD (0,0)).2
def branch (i : Nat) := ((kids table i).map fac).prod
def adjoin (i j : Nat) := table.idxOf (sorted (j :: kids table i))
def pack (js : List Nat) := js.foldr (fun j i => adjoin i j) 0
def code : Tree → Nat
  | .node ts => pack (ts.map code)

def reps := table.foldl (fun (a : Array Tree) m =>
    a.push (.node (m.map fun j => a[j]?.getD (.node [])))) #[]
def representative (i : Nat) : Tree := reps[i]?.getD (.node [])

def closed (i j : Nat) : Bool :=
  if wt i + wt j ≤ 11 then
    let k := adjoin i j
    decide (k < 3047 ∧ kids table k = sorted (j :: kids table i) ∧
      wt k = wt i + wt j ∧ branch k = fac j * branch i)
  else true

theorem closure :
    (List.range 3047).all (fun i => (List.range 3047).all (closed i)) = true := by
  native_decide
theorem entries : (List.range 3047).all (fun i =>
    decide (fac i = wt i * branch i ∧ code (representative i) = i ∧
      vertices (representative i) = wt i ∧
      table.idxOf (kids table i) = i ∧ kids table i = sorted (kids table i))) = true := by
  native_decide

theorem row {i : Nat} (hi : i < 3047) :
    fac i = wt i * branch i ∧ code (representative i) = i ∧
      vertices (representative i) = wt i ∧
      table.idxOf (kids table i) = i ∧ kids table i = sorted (kids table i) :=
  of_decide_eq_true (List.all_eq_true.mp entries i (List.mem_range.mpr hi))

theorem step {i j : Nat} (hi : i < 3047) (hj : j < 3047) (h : wt i + wt j ≤ 11) :
    adjoin i j < 3047 ∧ kids table (adjoin i j) = sorted (j :: kids table i) ∧
      wt (adjoin i j) = wt i + wt j ∧ branch (adjoin i j) = fac j * branch i := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp closure i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  simpa only [closed, if_pos h, decide_eq_true_eq] using e

def Encoded (t : Tree) :=
  code t < 3047 ∧ wt (code t) = vertices t ∧ fac (code t) = factorial t

def Packed (ts : List Tree) :=
  let k := pack (ts.map code)
  k < 3047 ∧ wt k = 1 + (ts.map vertices).sum ∧ branch k = (ts.map factorial).prod ∧
    (kids table k).Perm (ts.map code)

theorem empty : Packed [] := by
  have e : wt 0 = 1 ∧ branch 0 = 1 ∧ kids table 0 = [] := by native_decide
  simp [Packed, pack, e.1, e.2.1, e.2.2]

theorem cons (t : Tree) (ts : List Tree) (ht : Encoded t) (hs : Packed ts)
    (h : 1 + ((t :: ts).map vertices).sum ≤ 11) : Packed (t :: ts) := by
  obtain ⟨hi,wi,bi,pi⟩ := hs
  obtain ⟨hj,wj,fj⟩ := ht
  simp only [List.map_cons,List.sum_cons] at h
  obtain ⟨hk,wk,ek,bk⟩ := step hi hj (by rw [wi,wj]; omega)
  have ee : pack (code t :: ts.map code) = adjoin (pack (ts.map code)) (code t) := rfl
  simp only [Packed,List.map_cons,List.sum_cons,List.prod_cons,ee,wk,ek,bk,wi,wj,bi,fj]
  exact ⟨hk,by omega,trivial,(List.mergeSort_perm _ _).trans (pi.cons _)⟩

theorem complete (t : Tree) : vertices t ≤ 11 → Encoded t := by
  apply Tree.rec (motive_1 := fun u => vertices u ≤ 11 → Encoded u)
    (motive_2 := fun us => 1 + (us.map vertices).sum ≤ 11 → Packed us) _ _ _ t
  · intro ts ih h
    rw [vertices] at h
    obtain ⟨hi,wi,bi,_⟩ := ih h
    unfold Encoded
    rw [factorial,vertices,code,(row hi).1,wi,bi]
    exact ⟨hi,rfl,rfl⟩
  · exact fun _ => empty
  · intro u us hu hus h
    apply cons u us (hu _) (hus _) h
    all_goals simp only [List.map_cons,List.sum_cons] at h; omega

theorem packed (ts : List Tree) (h : vertices (.node ts) ≤ 11) : Packed ts := by
  rw [vertices] at h
  induction ts with
  | nil => exact empty
  | cons u us ih =>
    apply cons u us (complete u _) (ih _) h
    all_goals simp only [List.map_cons,List.sum_cons] at h; omega

theorem child_codes (ts : List Tree) (h : vertices (.node ts) ≤ 11) :
    (kids table (code (.node ts))).Perm (ts.map code) := by
  rw [code]
  exact (packed ts h).2.2.2

/-- Equal codes identify precisely equal multisets of child codes. -/
theorem canonical (xs ys : List Tree) (hx : vertices (.node xs) ≤ 11)
    (hy : vertices (.node ys) ≤ 11) :
    code (.node xs) = code (.node ys) ↔ (xs.map code).Perm (ys.map code) := by
  have x := child_codes xs hx
  have y := child_codes ys hy
  constructor
  · intro h
    rw [h] at x
    exact x.symm.trans y
  · intro p
    obtain ⟨_,_,_,ix,sx⟩ := row (complete _ hx).1
    obtain ⟨_,_,_,iy,sy⟩ := row (complete _ hy).1
    have sk {l : List Nat} (hl : l = sorted l) : l.Sorted (· ≤ ·) := by
      rw [hl]
      exact List.sorted_mergeSort' (· ≤ ·) _
    have eq := List.eq_of_perm_of_sorted (x.trans (p.trans y.symm)) (sk sx) (sk sy)
    exact ix.symm.trans ((congrArg (fun l => table.idxOf l) eq).trans iy)

def Match (z : Tree → ℝ) (w : Nat → ℝ) :=
  ∀ t : Tree, vertices t ≤ 11 → z t = w (code t)

theorem forcing {z w} (h : Match z w) :
    Match (treeForce z) (force table w) := by
  rintro ⟨ts⟩ ht
  have p := ((child_codes ts ht).map w).prod_eq
  unfold force mon
  rw [p,treeForce]
  clear p
  rw [vertices] at ht
  induction ts with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons,List.sum_cons] at ht
    change childrenProduct z us * z u = _
    rw [h u (by omega),ih (by omega),List.map_cons,List.map_cons,List.prod_cons,mul_comm]

theorem semantic (cs : List (ℝ × ℝ)) :
    Match (run treeForce cs).z (run (force table) cs).z := by
  suffices aux : ∀ (x : State Tree ℝ) (y : State Nat ℝ),
      Match x.z y.z → Match x.v y.v →
      Match (cs.foldl (stage treeForce) x).z (cs.foldl (stage (force table)) y).z from
    aux zero zero (fun _ _ => rfl) (fun _ _ => rfl)
  induction cs with
  | nil => exact fun _ _ hz _ => hz
  | cons ab cs ih =>
    intro x y hz hv
    apply ih
    all_goals
      intro t ht
      simp only [stage, hz t ht, hv t ht, forcing hz t ht]

def cuts : List (Nat × Nat × Nat) :=
  [(1,1,1),(2,2,2),(3,4,4),(4,8,8),(5,17,17),(6,37,35),(7,85,76),
   (8,200,164),(9,486,362),(10,1205,803),(11,3047,1808)]

theorem boundaries : cuts.all (fun q =>
    decide (q.1 ≤ 11 ∧ q.2.1 ≤ 3047 ∧ q.2 ∈ counts) &&
      (List.range 3047).all fun i => decide (i < q.2.1 ↔ wt i ≤ q.1)) = true := by
  native_decide

theorem bound {p n r} (hc : (p,n,r) ∈ cuts) :
    p ≤ 11 ∧ n ≤ 3047 ∧ (n,r) ∈ counts ∧ ∀ i < 3047, i < n ↔ wt i ≤ p := by
  have e := List.all_eq_true.mp boundaries _ hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,List.mem_range] at e
  exact ⟨e.1.1,e.1.2.1,e.1.2.2,e.2⟩

theorem target (cs : List (ℝ × ℝ)) {t} (ht : vertices t ≤ 11) :
    (run treeForce cs).z t = 1 / (factorial t : ℝ) ↔
    (run (force table) cs).z (code t) = exactR (code t) := by
  rw [semantic cs t ht, ← (complete t ht).2.2]
  change _ ↔ _ = ((1 / (fac (code t) : ℚ) : ℚ) : ℝ)
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]

/-- The right hand side quantifies over the entire inductive tree type. -/
theorem tree_reduction {p n r} (hc : (p,n,r) ∈ cuts) (cs : List (ℝ × ℝ)) :
    (keep n).length = r ∧ (keep n).eraseDups.length = r ∧
    ((∀ j ∈ keep n, (run (force table) cs).z j = exactR j) ↔
     (∀ t : Tree, vertices t ≤ p → (run treeForce cs).z t = 1 / (factorial t : ℝ))) := by
  obtain ⟨hp,hn,hc',he⟩ := bound hc
  obtain ⟨h1,h2,h3⟩ := order_reduction hc' cs
  refine ⟨h1,h2,h3.trans ?_⟩
  constructor
  · intro h t ht
    have ht' := ht.trans hp
    obtain ⟨hi,wi,_⟩ := complete t ht'
    exact (target cs ht').mpr (h _ ((he _ hi).mpr (wi.le.trans ht)))
  · intro h i hi
    have hi' := hi.trans_le hn
    obtain ⟨_,ri,vi,_⟩ := row hi'
    have hv := vi.le.trans ((he i hi').mp hi)
    have eq := (target cs (hv.trans hp)).mp (h _ hv)
    rw [ri] at eq
    exact eq

#print axioms canonical
#print axioms tree_reduction
end Williamson.Certificate.Enumeration
