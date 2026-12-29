import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue

/-!
Local error from a differential residual.
All estimates are two-sided at zero. No bound on the length of the time
interval is assumed. A local Lipschitz bound and the convex mean-value
inequality suffice to gain one power of h.
-/
namespace Williamson.Certificate.Sufficiency
open Asymptotics Filter Topology Metric
noncomputable section

/-- Cancel one power on the punctured neighborhood, then pass to zero by
continuity. This also covers p = 0. -/
theorem cancel_h {d p : ℕ} {g : ℝ → Fin d → ℝ} (hg : ContinuousAt g 0)
    (he : (fun h => h • g h) =O[𝓝 0] (fun h : ℝ => h ^ (p+1))) :
    g =O[𝓝 0] (fun h : ℝ => h ^ p) := by
  obtain ⟨C,hC⟩ := he.bound
  have cancel (h : ℝ) (hn : h ≠ 0) (hb : ‖h • g h‖ ≤ C * ‖h ^ (p+1)‖) :
      ‖g h‖ ≤ C * ‖h ^ p‖ := by
    rw [norm_smul, pow_succ', norm_mul, mul_left_comm C] at hb
    exact le_of_mul_le_mul_left hb (norm_pos_iff.mpr hn)
  have hlim : ContinuousAt (fun h : ℝ => C * ‖h ^ p‖) 0 :=
    continuousAt_const.mul (continuousAt_id.pow p).norm
  have hzero : ‖g 0‖ ≤ C * ‖(0 : ℝ) ^ p‖ := by
    apply le_of_tendsto_of_tendsto
      (hg.norm.tendsto.mono_left (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
      (hlim.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hb hn
    exact cancel h hn hb
  apply IsBigO.of_bound C
  filter_upwards [hC] with h hb
  by_cases hn : h = 0
  · subst h
    exact hzero
  · exact cancel h hn hb

/-- Apply the mean-value inequality on the closed ball of radius ‖h‖.
This works with no continuity assumption on the derivative. -/
private theorem integrate_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {p : ℕ} (hd : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t) (hz : f 0 = 0)
    (ho : g =O[𝓝 0] (fun h : ℝ => h ^ p)) :
    f =O[𝓝 0] (fun h : ℝ => h ^ (p+1)) := by
  obtain ⟨C,hC,hb⟩ := ho.exists_pos
  obtain ⟨ε,hε,h⟩ := eventually_nhds_iff_ball.mp (hd.and hb.bound)
  apply IsBigO.of_bound C
  refine eventually_nhds_iff_ball.mpr ⟨ε,hε,?_⟩
  intro a ha
  have hsub : closedBall (0 : ℝ) ‖a‖ ⊆ ball 0 ε := by
    intro t ht
    rw [mem_ball, dist_zero_right] at ha
    exact mem_ball.mpr ((mem_closedBall.mp ht).trans_lt ha)
  have bound (t : ℝ) (ht : t ∈ closedBall (0 : ℝ) ‖a‖) : ‖g t‖ ≤ C * ‖a‖ ^ p := by
    have ht' := mem_closedBall.mp ht
    rw [dist_zero_right] at ht'
    apply (h t (hsub ht)).2.trans
    rw [norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht' p) hC.le
  have e := (convex_closedBall (0 : ℝ) ‖a‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (h t (hsub ht)).1.hasDerivWithinAt) bound
    (show (0 : ℝ) ∈ closedBall (0 : ℝ) ‖a‖ from mem_closedBall_self (norm_nonneg _))
    (show a ∈ closedBall (0 : ℝ) ‖a‖ by simp)
  simpa only [hz, sub_zero, norm_pow, norm_mul, pow_succ, mul_assoc] using e

/-- A C¹ field is locally Lipschitz on a common neighborhood of both curves. -/
private theorem along_curves {d : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ}
    {y u : ℝ → Fin d → ℝ} (hF : ContDiff ℝ 1 F) (hy : ContinuousAt y 0)
    (hu : ContinuousAt u 0) (hi : u 0 = y 0) :
    (fun t => F (u t) - F (y t)) =O[𝓝 0] (fun t => u t - y t) := by
  obtain ⟨K,s,hs,hL⟩ := (hF.contDiffAt (x := y 0)).exists_lipschitzOnWith
  have hs' : s ∈ 𝓝 (u 0) := hi.symm ▸ hs
  apply IsBigO.of_bound (K : ℝ)
  filter_upwards [hu.tendsto.eventually_mem hs',hy.tendsto.eventually_mem hs] with t hu' hy'
  exact lipschitzOnWith_iff_norm_sub_le.mp hL hu' hy'

/-- A residual O(h^p) for a differentiable approximation implies a one-step
error O(h^(p+1)). Only the exact curve near time zero is used. -/
theorem flow_error {d p : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ} {y u : ℝ → Fin d → ℝ}
    (hF : ContDiff ℝ 1 F) (hy : ∀ᶠ t in 𝓝 0, HasDerivAt y (F (y t)) t)
    (hu : Differentiable ℝ u) (hi : u 0 = y 0)
    (he : (fun h => deriv u h - F (u h)) =O[𝓝 0] (fun h : ℝ => h ^ p)) :
    (fun h => u h - y h) =O[𝓝 0] (fun h : ℝ => h ^ (p+1)) := by
  have cy := hy.self_of_nhds.continuousAt
  have cu := (hu 0).continuousAt
  have hL := along_curves hF cy cu hi
  have hd : ∀ᶠ t in 𝓝 0, HasDerivAt (fun h => u h - y h) (deriv u t - F (y t)) t := by
    filter_upwards [hy] with t ht
    exact (hu t).hasDerivAt.fun_sub ht
  suffices bootstrap : ∀ k : ℕ, k ≤ p + 1 →
      (fun h => u h - y h) =O[𝓝 0] (fun h : ℝ => h ^ k) from bootstrap _ le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    simpa only [pow_zero] using
      isBigO_const_of_tendsto (cu.sub cy).tendsto (one_ne_zero (α := ℝ))
  | succ k ih =>
    intro hk
    have hk' := Nat.le_of_succ_le_succ hk
    have hp : (fun h : ℝ => h ^ p) =O[𝓝 0] (fun h => h ^ k) := by
      rcases hk'.eq_or_lt with h|h
      · subst k
        exact isBigO_refl _ _
      · exact (isLittleO_pow_pow h).isBigO
    apply integrate_order hd (sub_eq_zero.mpr hi)
    exact ((he.trans hp).add (hL.trans (ih (Nat.le_succ_of_le hk')))).congr_left
      fun t => sub_add_sub_cancel _ _ _

/-- Version accepting a scaled residual. A continuously differentiable
approximation gives the continuity needed to cancel h. -/
theorem flow_error_scaled {d p : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ}
    {y u : ℝ → Fin d → ℝ} (hF : ContDiff ℝ 1 F)
    (hy : ∀ᶠ t in 𝓝 0, HasDerivAt y (F (y t)) t)
    (hu : ContDiff ℝ 1 u) (hi : u 0 = y 0)
    (he : (fun h => h • (deriv u h - F (u h))) =O[𝓝 0] (fun h : ℝ => h ^ (p+1))) :
    (fun h => u h - y h) =O[𝓝 0] (fun h : ℝ => h ^ (p+1)) := by
  apply flow_error hF hy (hu.differentiable le_rfl) hi
  exact cancel_h (hu.continuous_deriv_one.sub (hF.continuous.comp hu.continuous)).continuousAt he

#print axioms cancel_h
#print axioms flow_error
#print axioms flow_error_scaled
end
end Williamson.Certificate.Sufficiency
