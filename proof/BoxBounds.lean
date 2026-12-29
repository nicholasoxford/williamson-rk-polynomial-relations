import BoxRun
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Boxes.Validated
open Metric
noncomputable section
set_option maxHeartbeats 1000000

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d : ℕ} {m : Method} {w : ℤ}

theorem scale_real : (scale : ℝ) = 10^120 := by rw [scale, Int.cast_pow, Int.cast_ofNat]
theorem radius_real : (radius : ℝ) = 10^78 := by rw [radius, Int.cast_pow, Int.cast_ofNat]
attribute [local irreducible] scale radius

def C (m : Method) : Mat (dim m) := Matrix.of fun i j => (entry m i j : ℝ) / scale

theorem isum_ok {a : Fin d → I} {f : Space d} (h : ∀ j, Holds (a j) (f j)) :
    Holds (isum a) (∑ j, f j) := by
  rw [Fin.sum_univ_def]
  unfold isum
  generalize List.finRange d = l
  induction l with
  | nil => simpa using holds_zero
  | cons i l ih =>
    rw [List.foldr_cons, List.map_cons, List.sum_cons]
    exact holds_add (h i) ih

theorem move_ok (i : Fin (dim m)) :
    Holds (move m (errors m (runJ m 0)) i) ((C m).mulVec (G m 0) i) := by
  have h0 : InBox (0 : Space (dim m)) 0 := by intro j; simp
  unfold move Matrix.mulVec dotProduct
  apply isum_ok
  intro k
  exact holds_mul (holds_point (entry m i k)) (G_ok (m := m) h0 k).1

theorem gap_ok {A : Mat (dim m)} {v : Errors (dim m)}
    (h : ∀ k j : Fin (dim m), Holds v[k].grad[j] (A k j)) (i j : Fin (dim m)) :
    Holds (gap m v i j) ((1 - C m * A) i j) := by
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, sub_eq_add_neg]
  unfold gap
  apply holds_add
  · split
    · exact holds_one
    · exact holds_zero
  · apply holds_neg
    apply isum_ok
    intro k
    exact holds_mul (holds_point (entry m i k)) (h k j)

theorem jacobian_ok {y : Space (dim m)} (h : InBox y w) :
    ∃ A : Mat (dim m), HasFDerivAt (G m) A.toLin'.toContinuousLinearMap y ∧
      ∀ i j : Fin (dim m), Holds (errors m (runJ m w))[i].grad[j] (A i j) := by
  have hh := fun i => (G_ok (m := m) h i).2
  choose a ha using hh
  let A : Mat (dim m) := Matrix.of a
  refine ⟨A, ?_, fun i j => (ha i).2 j⟩
  apply hasFDerivAt_pi'.2
  intro i
  convert (ha i).1 using 1
  ext x
  change A.toLin' x i = lin (a i) x
  rw [Matrix.toLin'_apply, lin_apply]
  rfl

theorem box_contains {y : Space d} (h : y ∈ closedBall 0 ((10:ℝ)^78 / 10^120)) :
    InBox y radius := by
  rw [mem_closedBall, dist_zero_right, ← radius_real, ← scale_real] at h
  intro j
  rw [← le_div_iff₀ positive, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm y j).trans h

theorem residual_bound (hm : m ∈ tables) (i : Fin (dim m)) :
    |(C m).mulVec (G m 0) i| ≤ (10:ℝ)^36 / 10^120 := by
  rw [← scale_real, le_div_iff₀ positive]
  apply (holds_mag (move_ok (m := m) i)).trans
  exact_mod_cast (checks hm).2.2.2.2.2.1 i

theorem jacobian_bound (hm : m ∈ tables) (y : Space (dim m))
    (hy : y ∈ closedBall 0 ((10:ℝ)^78 / 10^120)) :
    ∃ A : Mat (dim m), HasFDerivAt (G m) A.toLin'.toContinuousLinearMap y ∧
      ∀ i, ∑ j, |(1 - C m * A) i j| ≤ (10:ℝ)^93 / 10^120 := by
  obtain ⟨A, deriv, ha⟩ := jacobian_ok (m := m) (box_contains hy)
  refine ⟨A, deriv, fun i => ?_⟩
  rw [← scale_real, le_div_iff₀ positive, Finset.sum_mul]
  have ht := (checks hm).2.2.2.2.2.2 i
  rw [rowMag, Fin.sum_ofFn] at ht
  refine (Finset.sum_le_sum (fun j _ => holds_mag (gap_ok (m := m) ha i j))).trans ?_
  exact_mod_cast ht

#print axioms residual_bound
#print axioms jacobian_bound

end
end Boxes.Validated
