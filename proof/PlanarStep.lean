import PlanarSeries
import FlowError

/-! Propagate the series through arbitrary lists of stages and the exact flow. -/
namespace Williamson.Certificate.Planar
open Enumeration Necessity Filter Topology Asymptotics
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
open Sufficiency (Vec scale_bound flow_error_scaled)
variable {p d : ℕ} {D : Directions p d} {u v : ℝ → Vec d} {z w : Tree → ℝ}
    {F : Vec d → Vec d} {y : Vec d}

theorem Matches.kick (hF : ContDiff ℝ 1 F)
    (hs : Substitution D F y) (hu : Matches D u z) :
    Matches D (fun h => h • F (y + u h)) (treeForce z) := by
  have ht := (series_bound D z).trans_tendsto (tendsto_id (α := ℝ) (x := 𝓝 0))
  have hl : Tendsto u (𝓝 0) (𝓝 0) := by
    have hp : Tendsto (fun t : ℝ => t^(p+1)) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).pow (p+1)
    unfold Matches at hu
    simpa using (hu.trans_tendsto hp).add ht
  have ha : Tendsto (fun t => y + u t) (𝓝 0) (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add hl
  have hb : Tendsto (fun t => y + series D z t) (𝓝 0) (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add ht
  obtain ⟨K,s,hmem,hK⟩ := (hF.contDiffAt (x := y)).exists_lipschitzOnWith
  have hdiff : (fun t => F (y + u t) - F (y + series D z t)) =O[𝓝 0]
      (fun t => u t - series D z t) := by
    apply IsBigO.of_bound K
    filter_upwards [ha hmem,hb hmem] with t h1 h2
    simpa only [add_sub_add_left_eq_sub] using hK.norm_sub_le h1 h2
  have hr := scale_bound (p := p) (hdiff.trans hu)
  have hz := hs z
  unfold Matches at hz
  refine (hr.add hz).congr_left fun t => ?_
  rw [smul_sub, sub_add_sub_cancel]

theorem Matches.step (hF : ContDiff ℝ 1 F)
    (hs : Substitution D F y) (cs : List (ℝ × ℝ))
    (U : ℝ → State (Fin d) ℝ) (s : State Tree ℝ)
    (hu : Matches D (fun h => (U h).z - y) s.z)
    (hv : Matches D (fun h => (U h).v) s.v) :
    Matches D (fun h => (cs.foldl (stage (fun x i => h * F x i)) (U h)).z - y)
      (cs.foldl (stage treeForce) s).z := by
  induction cs generalizing U s with
  | nil => exact hu
  | cons ab cs ih =>
    have hk := Matches.kick hF hs hu
    simp only [add_sub_cancel] at hk
    have hw := (hv.smul ab.1).add hk
    simp only [List.foldl_cons]
    apply ih (fun h => stage (fun x i => h * F x i) (U h) ab) (stage treeForce s ab)
    · have hx := hu.add (hw.smul ab.2)
      simp only [sub_add_eq_add_sub] at hx
      exact hx
    · exact hw

theorem step_series (hF : ContDiff ℝ 1 F)
    (hs : Substitution D F y) (cs : List (ℝ × ℝ)) :
    Matches D (fun h => advance cs F y h - y) (run treeForce cs).z := by
  apply Matches.step hF hs cs (fun _ => ⟨y,0⟩) zero
  · simp only [sub_self]
    exact Matches.nil
  · exact Matches.nil

#print axioms step_series

theorem exact_series_rate (D : Directions p d) (a : Vec d) (h : ℝ) :
    h • deriv (fun t => a + series D Subtrees.target t) h =
      series D (treeForce Subtrees.target) h := by
  have hd : HasDerivAt (series D Subtrees.target)
      (∑ i, ((vertices i.val : ℝ) * h^(vertices i.val - 1) * Subtrees.target i.val) • D i) h := by
    exact HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i t => (t ^ vertices i.val * Subtrees.target i.val) • D i)
      (fun i _ => ((hasDerivAt_pow (vertices i.val) h).mul_const _).smul_const (D i))
  rw [(hd.const_add a).deriv, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hw := Subtrees.pos i.val
  rw [smul_smul, ← Subtrees.rate, ← Nat.sub_add_cancel hw]
  rw [Nat.add_sub_cancel, pow_succ]
  apply congrArg (· • D i)
  ring

theorem exact_series {F : Vec d → Vec d} {y : ℝ → Vec d} {D : Directions p d}
    (hF : ContDiff ℝ 1 F)
    (hy : ∀ᶠ t in 𝓝 0, HasDerivAt y (F (y t)) t)
    (hs : Substitution D F (y 0)) :
    Matches D (fun h => y h - y 0) Subtrees.target := by
  let u := fun t => y 0 + series D Subtrees.target t
  have hu : ContDiff ℝ 1 u := by
    apply ContDiff.add contDiff_const
    exact ContDiff.sum (f := fun i t => (t ^ vertices i.val * Subtrees.target i.val) • D i)
      (s := Finset.univ) (fun i _ =>
        ((contDiff_id.pow (vertices i.val)).mul contDiff_const).smul contDiff_const)
  have hi : u 0 = y 0 := by simp only [u, series_zero, add_zero]
  have he : (fun h => h • (deriv u h - F (u h))) =O[𝓝 0] (fun h : ℝ => h ^ (p+1)) := by
    have hr := hs Subtrees.target
    unfold Matches at hr
    refine hr.symm.congr_left fun h => ?_
    rw [smul_sub, show h • deriv u h = _ from exact_series_rate D (y 0) h]
  unfold Matches
  refine (flow_error_scaled hF hy hu hi he).symm.congr_left fun h => ?_
  exact sub_add_eq_sub_sub _ _ _

#print axioms exact_series_rate
#print axioms exact_series
end
end Williamson.Certificate.Planar
