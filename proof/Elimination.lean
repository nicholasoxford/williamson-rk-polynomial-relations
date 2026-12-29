import Forest
namespace Williamson.Certificate

def insertTerm (a : Int) (m : List Nat) : Row → Row
  | [] => [(a,m)]
  | (b,n)::r =>
    if m = n then (a+b,n)::r else (b,n)::insertTerm a m r

theorem insert_ev (z : Nat → ℝ) (a : Int) (m : List Nat) (r : Row) :
    ev z (insertTerm a m r) = a * mon z m + ev z r := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨b,n⟩ := p
    rw [insertTerm]
    split
    · subst m; simp only [ev,Int.cast_add]; ring
    · rw [ev, ih, ev]; ring

def addScaled (a : Int) : Row → Row → Row
  | [], b => b
  | (c,m)::r, b => insertTerm (a*c) m (addScaled a r b)

theorem scaled_ev (z : Nat → ℝ) (a : Int) (r b : Row) :
    ev z (addScaled a r b) = a * ev z r + ev z b := by
  induction r with
  | nil => simp [addScaled,ev]
  | cons p r ih =>
    obtain ⟨c,m⟩ := p
    rw [addScaled, insert_ev, ih, ev, Int.cast_mul]
    ring

def blend (rows : Array Row) : Links → Row
  | [] => []
  | (a,i)::l => addScaled a (rows[i]?.getD []) (blend rows l)

theorem blend_zero (z : Nat → ℝ) (rows : Array Row)
    (h : ∀ r ∈ rows, ev z r = 0) (l : Links) : ev z (blend rows l) = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a,i⟩ := p
    rw [blend,scaled_ev,ih]
    cases he : rows[i]? with
    | none => simp [ev]
    | some r => simp [h r (Array.mem_of_getElem? he)]

def agree (z w : Nat → ℝ) (known : List Nat) := ∀ j ∈ known, z j = w j

theorem mon_agree {z w : Nat → ℝ} {known : List Nat} (e : agree z w known)
    (m : List Nat) (h : m.all (fun i => known.contains i)) : mon z m = mon w m := by
  have he : m.map z = m.map w :=
    List.map_congr_left (fun j hj => e j (by simpa using (List.all_eq_true.mp h j hj)))
  unfold mon
  rw [he]

def supported (known : List Nat) (r : Row) :=
  r.all fun q => q.1 == 0 || q.2.all (fun j => known.contains j)

theorem ev_agree {z w : Nat → ℝ} {known : List Nat} (e : agree z w known)
    (r : Row) (h : supported known r) : ev z r = ev w r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨b,m⟩ := a
    simp only [supported,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    rw [ev,ev,ih h.2]
    rcases h.1 with hb|hm
    · simp [hb]
    · rw [mon_agree e m hm]

structure Step where
  pivot : Nat
  coeff : Int
  combo : Links

/-- Subtract the pivot term. Every other surviving term must be known. -/
def verify (rows : Array Row) (n : Nat) : List Nat → List Step → Bool
  | k, [] => (List.range n).all fun i => k.contains i
  | k, s::ss =>
    s.coeff != 0 &&
    supported k (insertTerm (-s.coeff) [s.pivot] (blend rows s.combo)) &&
    verify rows n (s.pivot :: k) ss

theorem recover {z w : Nat → ℝ} {rows : Array Row} (n : Nat)
    (hz : ∀ r ∈ rows, ev z r = 0) (hw : ∀ r ∈ rows, ev w r = 0)
    (steps : List Step) (k : List Nat) (e : agree z w k) (h : verify rows n k steps) :
    ∀ j < n, z j = w j := by
  induction steps generalizing k with
  | nil =>
    rw [verify] at h
    intro j hj
    exact e j (by simpa using List.all_eq_true.mp h j (List.mem_range.mpr hj))
  | cons s ss ih =>
    simp only [verify,Bool.and_eq_true,bne_iff_ne] at h
    have eq := ev_agree e _ h.1.2
    rw [insert_ev,insert_ev,blend_zero z rows hz,blend_zero w rows hw] at eq
    simp only [mon,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      add_zero] at eq
    have nn : ((-s.coeff : Int) : ℝ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr h.1.1
    have ep := mul_left_cancel₀ nn eq
    apply ih (s.pivot :: k) _ h.2
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ep
    · exact e _ hi

theorem cast_mon (z : Nat → ℚ) (m : List Nat) :
    ((mon z m : ℚ) : ℝ) = mon (fun i => (z i : ℝ)) m := by
  induction m with
  | nil => simp [mon]
  | cons i l ih => simp [mon] at ih ⊢; exact Or.inl ih

theorem cast_ev (z : Nat → ℚ) (r : Row) :
    ((ev z r : ℚ) : ℝ) = ev (fun i => (z i : ℝ)) r := by
  induction r with
  | nil => simp [ev]
  | cons a r ih =>
    obtain ⟨c,m⟩ := a
    rw [ev,ev,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,cast_mon,ih]

end Williamson.Certificate
