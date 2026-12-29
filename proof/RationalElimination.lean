import RelationIdeal

/-!
Elimination over commutative rational algebras. In particular this works in
a quotient by the raw relations, without assuming the quotient is reduced
or even a domain. Adapted from the real-valued proofs in Elimination.
-/
namespace Williamson.Rank.Raw
open Certificate MvPolynomial
noncomputable section
variable {A : Type} [CommRing A]
set_option maxHeartbeats 1800000

theorem insert_ev (z : Nat → A) (a : Int) (m : List Nat) (r : Row) :
    ev z (insertTerm a m r) = a * mon z m + ev z r := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨b,n⟩ := p
    rw [insertTerm]
    split
    · subst m; simp only [ev,Int.cast_add]; ring
    · rw [ev, ih, ev]; ring

theorem scaled_ev (z : Nat → A) (a : Int) (r b : Row) :
    ev z (addScaled a r b) = a * ev z r + ev z b := by
  induction r with
  | nil => simp [addScaled,ev]
  | cons p r ih =>
    obtain ⟨c,m⟩ := p
    rw [addScaled, insert_ev, ih, ev, Int.cast_mul]
    ring

theorem blend_zero (z : Nat → A) (rows : Array Row)
    (h : ∀ r ∈ rows, ev z r = 0) (l : Links) : ev z (blend rows l) = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a,i⟩ := p
    rw [blend,scaled_ev,ih]
    cases he : rows[i]? with
    | none => simp [ev]
    | some r => simp [h r (Array.mem_of_getElem? he)]

def agree (z w : Nat → A) (known : List Nat) := ∀ j ∈ known, z j = w j

theorem mon_agree {z w : Nat → A} {known : List Nat} (e : agree z w known)
    (m : List Nat) (h : m.all (fun i => known.contains i)) : mon z m = mon w m := by
  have he : m.map z = m.map w :=
    List.map_congr_left (fun j hj => e j (by simpa using (List.all_eq_true.mp h j hj)))
  unfold mon
  rw [he]

theorem ev_agree {z w : Nat → A} {known : List Nat} (e : agree z w known)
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

theorem recover [Algebra ℚ A] {z w : Nat → A} {rows : Array Row} (n : Nat)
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
    have nn : ((-s.coeff : Int) : ℚ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr h.1.1
    have ep : z s.pivot = w s.pivot := by
      have hev := congrArg (fun x : A => algebraMap ℚ A ((-s.coeff : Int) : ℚ)⁻¹ * x) eq
      have hc : algebraMap ℚ A ((-s.coeff : Int) : ℚ)⁻¹ * ((-s.coeff : Int) : A) = 1 := by
        simpa only [map_mul, map_one, map_intCast] using
          congrArg (algebraMap ℚ A) (inv_mul_cancel₀ nn)
      simp only [← mul_assoc,hc,one_mul] at hev
      exact hev
    apply ih (s.pivot :: k) _ h.2
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ep
    · exact e _ hi

/-- Retain row numbers to match the elimination plan. A row referring to
a later variable contributes the zero polynomial at this truncation. -/
def atCut (n : ℕ) := (checkedRows table).map fun l =>
  if supported (List.range n) l then l else []

theorem checked : counts.all (fun h => verify (atCut h.1) h.1 (keep h.1) (plan h.1)) = true := by
  native_decide

#print axioms recover
#print axioms checked
end
end Williamson.Rank.Raw
