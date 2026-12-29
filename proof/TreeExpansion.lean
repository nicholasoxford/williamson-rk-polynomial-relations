import TableOrder
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Vector-valued expansions with the same coefficients as the table recurrence.
The remainder is measured in the norm of the whole vector. -/
namespace Williamson.Certificate.Sufficiency
open Enumeration Necessity Filter Topology Asymptotics
noncomputable section
set_option maxHeartbeats 1500000

variable {n p d : ℕ}

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Directions (n d : ℕ) := Fin n → Vec d
abbrev TaylorMaps (d : ℕ) := (m : ℕ) → (Vec d [×m]→L[ℝ] Vec d)

def series (D : Directions n d) (z : ℕ → ℝ) (h : ℝ) : Vec d :=
  ∑ i : Fin n, (h ^ wt i.val * z i.val) • D i

theorem pow_bound {i j : ℕ} (h : j ≤ i) :
    (fun t : ℝ => t ^ i) =O[𝓝 0] (fun t => t ^ j) := by
  rcases h.eq_or_lt with he|hl
  · subst j
    exact isBigO_refl _ _
  · exact (isLittleO_pow_pow hl).isBigO

theorem term_bound {i j : ℕ} (h : j ≤ i) (z : ℝ) (u : Vec d) :
    (fun t : ℝ => (t ^ i * z) • u) =O[𝓝 0] (fun t => t ^ j) := by
  refine IsBigO.trans (g := fun t : ℝ => t ^ i) ?_ (pow_bound h)
  apply IsBigO.of_bound (‖z‖ * ‖u‖)
  exact Eventually.of_forall fun t => by rw [norm_smul, norm_mul]; exact le_of_eq (by ring)

theorem series_bound (hn : n ≤ 3047) (D : Directions n d) (z : ℕ → ℝ) :
    series D z =O[𝓝 0] (fun h => h) := by
  have e := IsBigO.sum (s := Finset.univ) (fun (i : Fin n) _ =>
    term_bound (show 1 ≤ wt i.val from weight_pos (i.isLt.trans_le hn)) (z i.val) (D i))
  simpa only [pow_one, series] using e

theorem series_zero (hn : n ≤ 3047) (D : Directions n d) (z : ℕ → ℝ) :
    series D z 0 = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [zero_pow (weight_pos (i.isLt.trans_le hn)).ne', zero_mul, zero_smul]

theorem scale_bound {g : ℝ → Vec d} (hg : g =O[𝓝 0] (fun t => t^(p+1))) :
    (fun h : ℝ => h • g h) =O[𝓝 0] (fun t => t^(p+1)) := by
  have h := (isBigO_refl (fun t : ℝ => t) (𝓝 0)).smul hg
  simp only [smul_eq_mul, ← pow_succ'] at h
  exact h.trans (pow_bound (Nat.le_succ _))

def Matches (p : ℕ) (D : Directions n d) (u : ℝ → Vec d) (z : ℕ → ℝ) :=
  (fun h => u h - series D z h) =O[𝓝 0] (fun h : ℝ => h^(p+1))

def Substitution (p : ℕ) (D : Directions n d) (F : Vec d → Vec d) (y : Vec d) :=
  ∀ z : ℕ → ℝ, Matches p D (fun h => h • F (y + series D z h)) (force table z)

variable {D : Directions n d} {u v : ℝ → Vec d} {z w : ℕ → ℝ}
    {F : Vec d → Vec d} {y : Vec d}

theorem Matches.add (hu : Matches p D u z) (hv : Matches p D v w) :
    Matches p D (fun h => u h + v h) (fun j => z j + w j) := by
  unfold Matches at *
  refine (hu.add hv).congr_left fun t => ?_
  simp only [series, mul_add, add_smul, Finset.sum_add_distrib]
  abel

theorem Matches.smul (hu : Matches p D u z) (c : ℝ) :
    Matches p D (fun h => c • u h) (fun j => c * z j) := by
  unfold Matches at *
  refine (hu.const_smul_left c).congr_left fun t => ?_
  simp only [Pi.smul_apply, smul_sub, series, Finset.smul_sum, smul_smul,
    mul_left_comm c]

theorem Matches.nil : Matches p D (fun _ => 0) (fun _ => 0) := by
  simpa only [Matches, series, mul_zero, zero_smul, Finset.sum_const_zero, sub_self]
    using (isBigO_zero (E' := Vec d) (fun t : ℝ => t^(p+1)) (𝓝 0))

end
end Williamson.Certificate.Sufficiency
