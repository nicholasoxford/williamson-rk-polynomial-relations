import ScalarBox
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Complex.BigOperators

/-! Unrolling the Williamson recurrence on the scalar test equation. -/

namespace Williamson.Scalar
open Finset

noncomputable def stablePoly (s : ℕ) (c : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ range (s+1), (c k : ℂ) * z^k

/-- One complete scalar step on the equation y' = λy, starting at one.
The argument z includes the step size. -/
noncomputable def scalar (s : ℕ) (x : ℕ → ℝ) (z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1,0)
  | i+1 =>
    let v := scalar s x z i
    let w := ((mixA s x i : ℝ) : ℂ) * v.2 + z * v.1
    (v.1 + (x i : ℂ) * w, w)

theorem high_zero (s : ℕ) (x : ℕ → ℝ) (i j : ℕ) (h : i < j) :
    coeffs s x i j = (0,0) := by
  induction i generalizing j with
  | zero => simp [coeffs, initial, Nat.ne_of_gt h]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => simp [coeffs, update, ih j (by omega), ih (j + 1) (by omega)]

theorem low_one (s : ℕ) (x : ℕ → ℝ) (i : ℕ) : coeffs s x i 0 = (1,0) := by
  cases i <;> rfl

private theorem drift (s : ℕ) (x : ℕ → ℝ) (i j : ℕ) :
    (coeffs s x (i+1) j).1 =
      (coeffs s x i j).1 + x i * (coeffs s x (i+1) j).2 := by
  cases j
  · simp [low_one]
  · rfl

private theorem kick (s : ℕ) (x : ℕ → ℝ) (i j : ℕ) :
    (coeffs s x (i+1) (j+1)).2 =
      mixA s x i * (coeffs s x i (j+1)).2 + (coeffs s x i j).1 := rfl

theorem scalar_eval (s : ℕ) (x : ℕ → ℝ) (z : ℂ) (i : ℕ) :
    (scalar s x z i).1 = stablePoly i (fun k => (coeffs s x i k).1) z ∧
    (scalar s x z i).2 = stablePoly i (fun k => (coeffs s x i k).2) z := by
  induction i with
  | zero => simp [scalar, stablePoly, low_one]
  | succ i ih =>
    have hv : (scalar s x z (i+1)).2 =
        stablePoly (i+1) (fun k => (coeffs s x (i+1) k).2) z := by
      change ((mixA s x i : ℝ) : ℂ) * (scalar s x z i).2 + z * (scalar s x z i).1 = _
      rw [ih.1, ih.2]
      unfold stablePoly
      have shift :
          (∑ k ∈ range (i+1), ((coeffs s x i (k+1)).2 : ℂ) * z^(k+1)) =
          ∑ k ∈ range (i+1), ((coeffs s x i k).2 : ℂ) * z^k := by
        have h := sum_range_succ' (fun k => ((coeffs s x i k).2 : ℂ) * z^k) (i+1)
        rw [sum_range_succ _ (i+1)] at h
        simpa [high_zero s x i (i+1) (by omega), low_one] using h.symm
      rw [← shift, sum_range_succ' _ (i+1)]
      simp only [low_one, Complex.ofReal_zero, zero_mul, add_zero, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      rw [kick, Complex.ofReal_add, Complex.ofReal_mul, pow_succ]
      ring
    refine ⟨?_, hv⟩
    change (scalar s x z i).1 + (x i : ℂ) * (scalar s x z (i+1)).2 = _
    rw [ih.1, hv]
    unfold stablePoly
    have extra :
        (∑ k ∈ range (i+1), ((coeffs s x i k).1 : ℂ) * z^k) =
        ∑ k ∈ range (i+1+1), ((coeffs s x i k).1 : ℂ) * z^k := by
      rw [sum_range_succ _ (i+1)]
      simp [high_zero s x i (i+1) (by omega)]
    rw [extra, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    dsimp only
    rw [drift, Complex.ofReal_add, Complex.ofReal_mul]
    ring

theorem scalar_polynomial (s : ℕ) (x : ℕ → ℝ) (z : ℂ) :
    (scalar s x z s).1 = stablePoly s (power s x) z := (scalar_eval s x z s).1

#print axioms scalar_polynomial
end Williamson.Scalar
