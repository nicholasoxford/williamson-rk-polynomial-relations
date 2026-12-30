import PlanarStep
import PlanarTaylor
import ClassicalOrder

/-!
The full tree criterion for every natural order. The reduction to a
smaller set of generators is a separate result with a finite cutoff.
-/
namespace Williamson.Certificate.Planar
open Enumeration Necessity Filter Topology Asymptotics
open Sufficiency (OneStep)
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1600000

variable {p : ℕ} {cs : List (ℝ × ℝ)} {k : WithTop ℕ∞}

theorem sufficient_all
    (ht : ∀ t : Tree, vertices t ≤ p → (run treeForce cs).z t = 1 / (factorial t : ℝ))
    (hk : ((p+1 : ℕ) : WithTop ℕ∞) ≤ k) : OneStep k p cs := by
  intro d F y hF hy
  have hf := hF.of_le hk
  have hf' : ContDiff ℝ 1 F := hf.of_le (by exact_mod_cast Nat.le_add_left 1 p)
  obtain ⟨D,hs⟩ := substitution_exists (p := p) hf (y 0)
  have ha := step_series hf' hs cs
  have hb := exact_series hf' hy hs
  unfold Matches at ha hb
  have he (h : ℝ) : series D (run treeForce cs).z h = series D Subtrees.target h :=
    Finset.sum_congr rfl fun i _ => by rw [ht i.val i.property]; rfl
  refine (ha.sub hb).congr_left fun t => ?_
  rw [he]
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

theorem one_step_all (p : ℕ) (hk : ((p+1 : ℕ) : WithTop ℕ∞) ≤ k)
    (cs : List (ℝ × ℝ)) :
    OneStep k p cs ↔ ∀ t : Tree, vertices t ≤ p →
      (run treeForce cs).z t = 1 / (factorial t : ℝ) :=
  ⟨fun h => necessary_all h.local_order, fun ht => sufficient_all ht hk⟩

theorem smooth_all (p : ℕ) (cs : List (ℝ × ℝ)) :
    OneStep ∞ p cs ↔ ∀ t : Tree, vertices t ≤ p →
      (run treeForce cs).z t = 1 / (factorial t : ℝ) :=
  one_step_all p (WithTop.coe_le_coe.mpr
    (show ((p+1 : ℕ) : ℕ∞) ≤ ⊤ from le_top)) cs

#print axioms sufficient_all
#print axioms one_step_all
#print axioms smooth_all
end
end Williamson.Certificate.Planar
