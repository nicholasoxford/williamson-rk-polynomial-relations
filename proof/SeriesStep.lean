import TreeExpansion

/-! Stability of truncated expansions through the two-register update. -/
namespace Williamson.Certificate.Sufficiency
open Enumeration Necessity Filter Topology Asymptotics
noncomputable section
set_option maxHeartbeats 1500000
variable {n p d : ℕ} {D : Directions n d} {u v : ℝ → Vec d} {z w : ℕ → ℝ}
    {F : Vec d → Vec d} {y : Vec d}

theorem Matches.kick (hn : n ≤ 3047) (hF : ContDiff ℝ 1 F)
    (hs : Substitution p D F y) (hu : Matches p D u z) :
    Matches p D (fun h => h • F (y + u h)) (force table z) := by
  have ht := (series_bound hn D z).trans_tendsto (tendsto_id (α := ℝ) (x := 𝓝 0))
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

theorem Matches.step (hn : n ≤ 3047) (hF : ContDiff ℝ 1 F)
    (hs : Substitution p D F y) (cs : List (ℝ × ℝ))
    (U : ℝ → State (Fin d) ℝ) (s : State ℕ ℝ)
    (hu : Matches p D (fun h => (U h).z - y) s.z)
    (hv : Matches p D (fun h => (U h).v) s.v) :
    Matches p D (fun h => (cs.foldl (stage (fun x i => h * F x i)) (U h)).z - y)
      (cs.foldl (stage (force table)) s).z := by
  induction cs generalizing U s with
  | nil => exact hu
  | cons ab cs ih =>
    have hk := Matches.kick hn hF hs hu
    simp only [add_sub_cancel] at hk
    have hw := (hv.smul ab.1).add hk
    simp only [List.foldl_cons]
    apply ih (fun h => stage (fun x i => h * F x i) (U h) ab) (stage (force table) s ab)
    · have hx := hu.add (hw.smul ab.2)
      simp only [sub_add_eq_add_sub] at hx
      exact hx
    · exact hw

theorem step_series (hn : n ≤ 3047) (hF : ContDiff ℝ 1 F)
    (hs : Substitution p D F y) (cs : List (ℝ × ℝ)) :
    Matches p D (fun h => advance cs F y h - y) (run (force table) cs).z := by
  apply Matches.step hn hF hs cs (fun _ => ⟨y,0⟩) zero
  · simp only [sub_self]
    exact Matches.nil
  · exact Matches.nil

#print axioms step_series
end
end Williamson.Certificate.Sufficiency
