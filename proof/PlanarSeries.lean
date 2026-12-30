import BoundedTree
import TreeExpansion

/-!
Truncate by the vertex count on the inductive tree type. A parent is
determined by an ordered tuple. Admissible inputs are finite at any order,
so the construction needs no enumeration certificate.
-/
namespace Williamson.Certificate.Planar
open Enumeration Necessity Filter Topology Asymptotics
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

open Sufficiency (Vec TaylorMaps term_bound)
variable {p d : ℕ}
abbrev Directions (p d : ℕ) := Small p → Vec d

def series (D : Directions p d) (z : Tree → ℝ) (h : ℝ) : Vec d :=
  ∑ i : Small p, (h ^ vertices i.val * z i.val) • D i

theorem series_bound (D : Directions p d) (z : Tree → ℝ) :
    series D z =O[𝓝 0] (fun h => h) := by
  have e := IsBigO.sum (s := Finset.univ) (fun (i : Small p) _ =>
    term_bound (show 1 ≤ vertices i.val from Subtrees.pos i.val) (z i.val) (D i))
  simpa only [pow_one, series] using e

theorem series_zero (D : Directions p d) (z : Tree → ℝ) :
    series D z 0 = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [zero_pow (Subtrees.pos i.val).ne', zero_mul, zero_smul]

def Matches (D : Directions p d) (u : ℝ → Vec d) (z : Tree → ℝ) :=
  (fun h => u h - series D z h) =O[𝓝 0] (fun h : ℝ => h^(p+1))

def Substitution (D : Directions p d) (F : Vec d → Vec d) (y : Vec d) :=
  ∀ z : Tree → ℝ, Matches D (fun h => h • F (y + series D z h)) (treeForce z)

variable {D : Directions p d} {u v : ℝ → Vec d} {z w : Tree → ℝ}
    {F : Vec d → Vec d} {y : Vec d}

theorem Matches.add (hu : Matches D u z) (hv : Matches D v w) :
    Matches D (fun h => u h + v h) (fun j => z j + w j) := by
  unfold Matches at *
  refine (hu.add hv).congr_left fun t => ?_
  simp only [series, mul_add, add_smul, Finset.sum_add_distrib]
  abel

theorem Matches.smul (hu : Matches D u z) (c : ℝ) :
    Matches D (fun h => c • u h) (fun j => c * z j) := by
  unfold Matches at *
  refine (hu.const_smul_left c).congr_left fun t => ?_
  simp only [Pi.smul_apply, smul_sub, series, Finset.smul_sum, smul_smul,
    mul_left_comm c]

theorem Matches.nil : Matches D (fun _ => 0) (fun _ => 0) := by
  simpa only [Matches, series, mul_zero, zero_smul, Finset.sum_const_zero, sub_self]
    using (isBigO_zero (E' := Vec d) (fun t : ℝ => t^(p+1)) (𝓝 0))

def assemble (p : ℕ) {d : ℕ} (M : TaylorMaps d) (D : Directions p d)
    (i : Small p) : Vec d :=
  ∑ m ∈ Finset.range (p+1), ∑ a : Fin m → Small p,
    if degree a ≤ p ∧ parent a = i.val then M m (fun k => D (a k)) else 0

theorem assemble_congr {p d : ℕ} (M : TaylorMaps d)
    {D E : Directions p d} (i : Small p) (h : ∀ j : Small p, vertices j.val < vertices i.val → D j = E j) :
    assemble p M D i = assemble p M E i := by
  unfold assemble
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : degree a ≤ p ∧ parent a = i.val
  · rw [if_pos ha, if_pos ha]
    have he : (fun k => D (a k)) = (fun k => E (a k)) := by
      funext k
      apply h
      rw [← ha.2]
      exact (parent_data a ha.1).2.2.1 k
    rw [he]
  · rw [if_neg ha, if_neg ha]

theorem fixed_directions {p d : ℕ} (M : TaylorMaps d) :
    ∃ D : Directions p d, ∀ i, D i = assemble p M D i := by
  have aux (k : ℕ) : ∃ D : Directions p d, ∀ i : Small p, vertices i.val < k → D i = assemble p M D i := by
    induction k with
    | zero => exact ⟨0, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨assemble p M D, fun i hi => assemble_congr M i ?_⟩
      exact fun j hj => hD j (hj.trans_le (Nat.le_of_lt_succ hi))
  obtain ⟨D, hD⟩ := aux (p+1)
  exact ⟨D, fun i => hD i (Nat.lt_succ_of_le i.property)⟩

#print axioms fixed_directions
end
end Williamson.Certificate.Planar
