import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
The one-dimensional Taylor estimate on the segment t ↦ t • x gives a
uniform remainder bound in all directions, because the operator norm of
the (p+1)-st Fréchet derivative is bounded near the origin.
-/
namespace Williamson.Certificate.Sufficiency
open Asymptotics Filter Topology Metric Set
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 800000

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The diagonal multilinear Taylor formula at zero, for maps between
arbitrary real normed spaces. The estimate includes the case p = 0. -/
theorem taylor_at_zero {p : ℕ} {G : E → V} (hG : ContDiff ℝ (p+1 : ℕ) G) :
    (fun x => G x - ∑ m ∈ Finset.range (p+1),
      (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m G 0 (fun _ => x)) =O[𝓝 0]
    (fun x : E => ‖x‖ ^ (p+1)) := by
  let C := ‖iteratedFDeriv ℝ (p+1) G 0‖ + 1
  have hop : IsOpen {z | ‖iteratedFDeriv ℝ (p+1) G z‖ < C} :=
    isOpen_lt hG.continuous_iteratedFDeriv'.norm continuous_const
  obtain ⟨δ,hδ,hbound⟩ := Metric.isOpen_iff.mp hop 0
    (show ‖iteratedFDeriv ℝ (p+1) G 0‖ < C from lt_add_one _)
  refine isBigO_iff.mpr ⟨C / (p.factorial : ℝ), ?_⟩
  filter_upwards [ball_mem_nhds (0 : E) hδ] with x hx
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have hL (t : ℝ) : L t = t • x := rfl
  have hg : ContDiff ℝ (p+1 : ℕ) (G ∘ L) := hG.comp L.contDiff
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have line (m : ℕ) (hm : m ≤ p+1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin m (G ∘ L) (Icc 0 1) t =
        iteratedFDeriv ℝ m G (L t) (fun _ => x) := by
    have hle : (m : WithTop ℕ∞) ≤ (↑(p+1 : ℕ)) := by exact_mod_cast hm
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hg.of_le hle).contDiffAt ht,
      iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hG t hle]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL, one_smul]
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (p+1) (G ∘ L) (Icc 0 1) t‖ ≤ C * ‖x‖ ^ (p+1) := by
    have ht' : L t ∈ ball (0 : E) δ := by
      rw [mem_ball, dist_zero_right, hL, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      rw [mem_ball, dist_zero_right] at hx
      exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hx
    have hnorm : ‖iteratedFDeriv ℝ (p+1) G (L t)‖ ≤ C := le_of_lt (hbound ht')
    rw [line (p+1) le_rfl t ht]
    calc
      _ ≤ ‖iteratedFDeriv ℝ (p+1) G (L t)‖ * ∏ _ : Fin (p+1), ‖x‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ C * ‖x‖ ^ (p+1) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_right hnorm (pow_nonneg (norm_nonneg x) _)
  have he : taylorWithinEval (G ∘ L) p (Icc 0 1) 0 1 =
      ∑ m ∈ Finset.range (p+1), (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m G 0 (fun _ => x) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro m hm
    rw [line m (Finset.mem_range.mp hm).le 0 (left_mem_Icc.mpr zero_le_one)]
    simp
  have hc : ContDiffOn ℝ (p+1) (G ∘ L) (Icc (0 : ℝ) 1) := by
    simpa using hg.contDiffOn (s := Icc (0 : ℝ) 1)
  have h := taylor_mean_remainder_bound (n := p) zero_le_one hc (right_mem_Icc.mpr zero_le_one) hb
  rw [he, Function.comp_apply, hL, one_smul, sub_zero, one_pow, mul_one,
    ← div_mul_eq_mul_div] at h
  simpa only [norm_pow, norm_norm] using h

theorem smooth_taylor_finite {d p : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ}
    (hF : ContDiff ℝ (p+1 : ℕ) F) (y : Fin d → ℝ) :
    ∃ M : (m : ℕ) → ((Fin d → ℝ) [×m]→L[ℝ] (Fin d → ℝ)),
      (fun x => F (y+x) - ∑ m ∈ Finset.range (p+1), M m (fun _ => x)) =O[𝓝 0]
        (fun x : Fin d → ℝ => ‖x‖ ^ (p+1)) := by
  let G := fun x => F (y+x)
  have hg : ContDiff ℝ (p+1 : ℕ) G := hF.comp (contDiff_const.add contDiff_id)
  exact ⟨fun m => (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m G 0, taylor_at_zero hg⟩

theorem smooth_taylor_infty {d p : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ}
    (hF : ContDiff ℝ ∞ F) (y : Fin d → ℝ) :
    ∃ M : (m : ℕ) → ((Fin d → ℝ) [×m]→L[ℝ] (Fin d → ℝ)),
      (fun x => F (y+x) - ∑ m ∈ Finset.range (p+1), M m (fun _ => x)) =O[𝓝 0]
        (fun x : Fin d → ℝ => ‖x‖ ^ (p+1)) :=
  smooth_taylor_finite (hF.of_le
    (WithTop.coe_le_coe.mpr (show ((p+1 : ℕ) : ℕ∞) ≤ ⊤ from le_top))) y

/-- In this version of mathlib, the order ⊤ is ω. The preceding two
versions suffice under weaker regularity hypotheses. -/
theorem smooth_taylor {d p : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ}
    (hF : ContDiff ℝ ⊤ F) (y : Fin d → ℝ) :
    ∃ M : (m : ℕ) → ((Fin d → ℝ) [×m]→L[ℝ] (Fin d → ℝ)),
      (fun x => F (y+x) - ∑ m ∈ Finset.range (p+1), M m (fun _ => x)) =O[𝓝 0]
        (fun x : Fin d → ℝ => ‖x‖ ^ (p+1)) :=
  smooth_taylor_finite (hF.of_le le_top) y

#check smooth_taylor_finite
#print axioms taylor_at_zero
#print axioms smooth_taylor_finite
#print axioms smooth_taylor_infty
#print axioms smooth_taylor

end
end Williamson.Certificate.Sufficiency
