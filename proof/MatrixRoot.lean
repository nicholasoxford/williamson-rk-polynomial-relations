import Analysis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A validated center correction and a uniform row-sum estimate suffice.
No assumption that the preconditioner is an exact inverse is needed. -/
namespace Williamson.MatrixRoot
noncomputable section
open Metric
open scoped NNReal
set_option maxHeartbeats 2000000

abbrev V (d : ℕ) := Fin d → ℝ
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
variable {d : ℕ} {A C : M d} {k : ℝ}

theorem row_norm (hk : 0 ≤ k) (h : ∀ i, ∑ j, |A i j| ≤ k) (x : V d) :
    ‖A.mulVec x‖ ≤ k * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hk (norm_nonneg _))).mpr
  intro i
  change ‖∑ j, A i j * x j‖ ≤ _
  calc
    _ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |A i j| * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Real.norm_eq_abs (A i j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ ≤ k * ‖x‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

theorem regular (hk : 0 ≤ k) (hlt : k < 1)
    (h : ∀ i, ∑ j, |(1 - C * A) i j| ≤ k) :
    Function.Bijective C.toLin' ∧ Function.Bijective A.toLin' := by
  have inj : Function.Injective (C * A).toLin' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [Matrix.toLin'_apply] at hx
    have hx' := row_norm hk h x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hx, sub_zero] at hx'
    by_contra hn
    exact (not_lt_of_ge hx') (by simpa using mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hn))
  have sur : Function.Surjective C.toLin' := by
    intro y
    obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective inj y
    refine ⟨A.mulVec x, ?_⟩
    rwa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.toLin'_apply]
  have injA : Function.Injective A.toLin' := by
    intro x y e
    apply inj
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.toLin'_apply A, ← Matrix.toLin'_apply A, e]
  exact ⟨⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩,
    ⟨injA, LinearMap.surjective_of_injective injA⟩⟩

theorem validated {G : V d → V d} {r e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e)
    (hk : 0 ≤ k) (hlt : k < 1) (strict : e + k * r < r)
    (base : ∀ i, |C.mulVec (G 0) i| ≤ e)
    (jac : ∀ y ∈ closedBall (0 : V d) r, ∃ J : M d,
      HasFDerivAt G J.toLin'.toContinuousLinearMap y ∧
      ∀ i, ∑ j, |(1 - C * J) i j| ≤ k) :
    (∃! y, y ∈ closedBall (0 : V d) r ∧ G y = 0) ∧
    ∀ y ∈ closedBall (0 : V d) r, ∃ L : V d ≃L[ℝ] V d,
      HasFDerivAt G (L : V d →L[ℝ] V d) y := by
  constructor
  · obtain ⟨J, _, rows⟩ := jac 0 (mem_closedBall_self hr)
    let L := (LinearEquiv.ofBijective C.toLin' (regular hk hlt rows).1).toContinuousLinearEquiv
    have spec (x : V d) : L x = C.mulVec x := Matrix.toLin'_apply _ _
    have h0 : ‖L (G 0)‖ ≤ e := by
      rw [spec, pi_norm_le_iff_of_nonneg he]
      intro i
      rw [Real.norm_eq_abs]
      exact base i
    have estimates (y : V d) (hy : y ∈ closedBall (0 : V d) r) :
        DifferentiableAt ℝ (fun x => x - L (G x)) y ∧
        ‖fderiv ℝ (fun x => x - L (G x)) y‖ ≤ k := by
      obtain ⟨D, hd, hs⟩ := jac y hy
      let B := D.toLin'.toContinuousLinearMap
      let T := (L : V d →L[ℝ] V d)
      have der : HasFDerivAt (fun x => x - L (G x))
          (ContinuousLinearMap.id ℝ (V d) - T.comp B) y :=
        (hasFDerivAt_id (𝕜 := ℝ) y).sub (T.hasFDerivAt.comp y hd)
      refine ⟨der.differentiableAt, ?_⟩
      rw [der.fderiv]
      apply ContinuousLinearMap.opNorm_le_bound _ hk
      intro x
      change ‖x - L (D.toLin' x)‖ ≤ _
      rw [spec, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
      simpa only [Matrix.sub_mulVec, Matrix.one_mulVec] using row_norm hk hs x
    let K : ℝ≥0 := ⟨k,hk⟩
    apply box_root G L 0 r K hr (NNReal.coe_lt_coe.mp hlt)
    · exact lt_of_le_of_lt (add_le_add h0 le_rfl) strict
    · exact fun y hy => (estimates y hy).1
    · exact fun y hy => NNReal.coe_le_coe.mp (estimates y hy).2
  · intro y hy
    obtain ⟨J,hd,hs⟩ := jac y hy
    exact ⟨(LinearEquiv.ofBijective J.toLin' (regular hk hlt hs).2).toContinuousLinearEquiv, hd⟩

#print axioms validated
end
end Williamson.MatrixRoot
