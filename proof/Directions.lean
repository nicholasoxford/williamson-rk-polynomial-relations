import Children
import TreeExpansion

/-!
Collect the Taylor contributions with the same parent. The child indices
are strictly smaller, so one application of the assembly map extends the
fixed prefix by one coordinate.
-/
namespace Williamson.Certificate.Sufficiency
open Enumeration Necessity
noncomputable section

def assemble {n d : ℕ} (p : ℕ) (M : TaylorMaps d) (D : Directions n d)
    (i : Fin n) : Vec d :=
  ∑ m ∈ Finset.range (p+1), ∑ a : Fin m → Fin n,
    if degree a ≤ p ∧ parent a = i.val then M m (fun k => D (a k)) else 0

theorem assemble_congr {p n r d : ℕ} (hc : (p,n,r) ∈ cuts) (M : TaylorMaps d)
    {D E : Directions n d} (i : Fin n) (h : ∀ j : Fin n, j.val < i.val → D j = E j) :
    assemble p M D i = assemble p M E i := by
  unfold assemble
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : degree a ≤ p ∧ parent a = i.val
  · rw [if_pos ha, if_pos ha]
    have he : (fun k => D (a k)) = (fun k => E (a k)) := by
      funext k
      apply h
      rw [← ha.2]
      exact (parent_data hc a ha.1).2.2.1 k
    rw [he]
  · rw [if_neg ha, if_neg ha]

theorem fixed_directions {p n r d : ℕ} (hc : (p,n,r) ∈ cuts) (M : TaylorMaps d) :
    ∃ D : Directions n d, ∀ i, D i = assemble p M D i := by
  have aux (k : ℕ) : ∃ D : Directions n d, ∀ i : Fin n, i.val < k → D i = assemble p M D i := by
    induction k with
    | zero => exact ⟨0, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨assemble p M D, fun i hi => assemble_congr hc M i ?_⟩
      exact fun j hj => hD j (hj.trans_le (Nat.le_of_lt_succ hi))
  obtain ⟨D, hD⟩ := aux n
  exact ⟨D, fun i => hD i i.isLt⟩

#print axioms fixed_directions
end
end Williamson.Certificate.Sufficiency
