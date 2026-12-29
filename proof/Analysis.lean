import Reductions
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.Contracting

namespace Williamson
open Metric Filter Set
open scoped Topology NNReal
set_option maxHeartbeats 1600000

/-- Inverse function argument for a selected square slice. A relation
    vanishing along the slice is the zero polynomial. -/
theorem no_relation {n : Nat} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)}
    (der : HasStrictFDerivAt f (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x)
    (p : MvPolynomial (Fin n) ℝ) (h : ∀ u, MvPolynomial.eval (f u) p = 0) :
    p = 0 := by
  have hr : range f ∈ 𝓝 (f x) := by
    rw [← der.map_nhds_eq_of_equiv, Filter.mem_map]
    exact mem_of_superset univ_mem (fun u _ => ⟨u,rfl⟩)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hr
  apply MvPolynomial.funext_set (fun i => ball (f x i) r)
  · intro i
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  · intro y hy
    have hb : y ∈ ball (f x) r := by
      rw [mem_ball, dist_eq_norm]
      apply (pi_norm_lt_iff hr).mpr
      intro i
      simpa only [mem_ball,dist_eq_norm,Pi.sub_apply] using hy i (mem_univ i)
    obtain ⟨u,rfl⟩ := hs hb
    rw [map_zero,h u]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Common existence and uniqueness argument. The derivative and residual
    bounds enter as hypotheses, separate from their numerical certification. -/
theorem box_root (G : E → E) (C : E ≃L[ℝ] E) (x : E) (r : ℝ) (K : ℝ≥0)
    (hr : 0 ≤ r) (hk : K < 1)
    (small : ‖C (G x)‖ + K*r < r)
    (diff : ∀ y ∈ closedBall x r, DifferentiableAt ℝ (fun t => t - C (G t)) y)
    (bound : ∀ y ∈ closedBall x r, ‖fderiv ℝ (fun t => t - C (G t)) y‖₊ ≤ K) :
    ∃! y, y ∈ closedBall x r ∧ G y = 0 := by
  let T := fun t => t - C (G t)
  let S := closedBall x r
  have xs : x ∈ S := mem_closedBall_self hr
  have lip : LipschitzOnWith K T S :=
    (convex_closedBall x r).lipschitzOnWith_of_nnnorm_fderiv_le diff bound
  have move : dist (T x) x = ‖C (G x)‖ := by
    rw [dist_eq_norm]; simp [T]
  have inside : MapsTo T S S := by
    intro y hy
    apply mem_closedBall.mpr
    calc
      _ ≤ dist (T y) (T x) + dist (T x) x := dist_triangle _ _ _
      _ ≤ K * r + ‖C (G x)‖ := by
        rw [move]
        exact add_le_add_right ((lip.dist_le_mul y hy x xs).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) K.coe_nonneg)) _
      _ ≤ r := by rw [add_comm]; exact small.le
  have con : ContractingWith K (inside.restrict T S S) := by
    refine ⟨hk,LipschitzWith.of_dist_le_mul ?_⟩
    exact fun a b => lip.dist_le_mul a a.property b b.property
  obtain ⟨y,hy,fy,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete inside con xs (edist_ne_top _ _)
  have iff0 (u : E) : Function.IsFixedPt T u ↔ G u = 0 := by
    simp [Function.IsFixedPt,T]
  refine ⟨y,⟨hy,(iff0 y).mp fy⟩,?_⟩
  rintro t ⟨ht,gt⟩
  have he : (⟨t,ht⟩ : S) = ⟨y,hy⟩ :=
    con.fixedPoint_unique' (Subtype.ext ((iff0 t).mpr gt)) (Subtype.ext fy)
  exact congrArg Subtype.val he

/-- Exact-path version of the alternating identity. -/
theorem exact_identity {T : Type} {F : (T → ℝ) → T → ℝ} (p : Pattern T)
    (fits : p.Fits F) (z : ℝ → T → ℝ) (init : ∀ i, z 0 i = 0)
    (ode : ∀ i u, HasDerivAt (fun t => z t i) (F (z u) i) u) (u : ℝ) :
    p.H (z u) = 0 := by
  have hz (s : ℝ) : HasDerivAt (fun t => p.H (z t)) 0 s := by
    have d i j := (ode i s).fun_sub (ode j s)
    have dx := d p.u1 p.u2
    have dy := d p.u3 p.u4
    have dz := d p.u5 p.u6
    have dd := ((d p.w1 p.w2).fun_add (d p.w3 p.w4)).fun_add (d p.w5 p.w6)
    have res := ((((ode p.a s).fun_mul dx).fun_add ((ode p.b s).fun_mul dy)).fun_add
      ((ode p.c s).fun_mul dz)).fun_sub dd
    obtain ⟨h₁,h₂,h₃,h₄⟩ := fits (z s)
    simp only [Pattern.X,Pattern.Y,Pattern.Z,Pattern.D] at h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄] at res
    convert res using 1
    ring
  have he := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) u 0
  simpa [Pattern.H,Pattern.D,init] using he

#print axioms no_relation
#print axioms box_root
#print axioms exact_identity
end Williamson
