import TreeExpansion
import FlowError

/-!
The exact tree weights give a polynomial with the prescribed initial value.
Along this polynomial the substitution estimate bounds the scaled differential
residual. The flow error estimate then controls the full local solution.
-/
namespace Williamson.Certificate.Sufficiency
open Enumeration Necessity Asymptotics Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {n d p : ℕ}

/-- The derivative of the weighted series follows from the exact coordinate
rates on the triangular table system. This identity holds also at h = 0. -/
theorem exact_series_rate (hn : n ≤ 3047) (D : Directions n d) (a : Vec d) (h : ℝ) :
    h • deriv (fun t => a + series D exactR t) h = series D (force table exactR) h := by
  have hd : HasDerivAt (series D exactR) (∑ i, field n (path n h) i • D i) h := by
    exact HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i t => path n t i • D i)
      (fun i _ => (hasDerivAt_pi.mp (path_deriv hn h) i).smul_const (D i))
  rw [(hd.const_add a).deriv, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hw := weight_pos (i.isLt.trans_le hn)
  rw [smul_smul, path, field_scale hn, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hw]

theorem exact_series {F : Vec d → Vec d} {y : ℝ → Vec d} {D : Directions n d}
    (hn : n ≤ 3047) (hF : ContDiff ℝ 1 F)
    (hy : ∀ᶠ t in 𝓝 0, HasDerivAt y (F (y t)) t)
    (hs : Substitution p D F (y 0)) :
    Matches p D (fun h => y h - y 0) exactR := by
  let u := fun t => y 0 + series D exactR t
  have hu : ContDiff ℝ 1 u := by
    apply ContDiff.add contDiff_const
    exact ContDiff.sum (f := fun i t => (t ^ wt i.val * exactR i.val) • D i)
      (s := Finset.univ) (fun i _ =>
        ((contDiff_id.pow (wt i.val)).mul contDiff_const).smul contDiff_const)
  have hi : u 0 = y 0 := by simp only [u, series_zero hn, add_zero]
  have he : (fun h => h • (deriv u h - F (u h))) =O[𝓝 0] (fun h : ℝ => h ^ (p+1)) := by
    have hr := hs exactR
    unfold Matches at hr
    refine hr.symm.congr_left fun h => ?_
    rw [smul_sub, show h • deriv u h = _ from exact_series_rate hn D (y 0) h]
  unfold Matches
  refine (flow_error_scaled hF hy hu hi he).symm.congr_left fun h => ?_
  exact sub_add_eq_sub_sub _ _ _

#check exact_series
#print axioms exact_series_rate
#print axioms exact_series
end
end Williamson.Certificate.Sufficiency
