import SeriesTaylor
import SeriesStep
import SeriesFlow
import OrderNecessity
import OrderBoxes

/-!
Equivalence of the certified order conditions and the classical one-step
norm estimate. Neither elementary differentials nor a formal B-series
substitution rule occur in the hypotheses.
-/
namespace Williamson.Certificate.Sufficiency
open Enumeration Necessity Filter Topology Asymptotics
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1600000
variable {p n r d : ℕ} {cs : List (ℝ × ℝ)} {k : WithTop ℕ∞}

def OneStep (k : WithTop ℕ∞) (p : ℕ) (cs : List (ℝ × ℝ)) : Prop :=
  ∀ (d : ℕ) (F : Vec d → Vec d) (y : ℝ → Vec d), ContDiff ℝ k F →
    (∀ᶠ t in 𝓝 0, HasDerivAt y (F (y t)) t) →
    (fun h => advance cs F (y 0) h - y h) =O[𝓝 0] (fun h : ℝ => h^(p+1))

theorem OneStep.local_order (h : OneStep k p cs) : LocalOrder k p cs :=
  of_bigO fun d F y hf hy => (h d F y hf hy).mono nhdsWithin_le_nhds

theorem sufficient (hc : (p,n,r) ∈ cuts)
    (ht : ∀ j < n, (run (force table) cs).z j = exactR j)
    (hk : ((p+1 : ℕ) : WithTop ℕ∞) ≤ k) : OneStep k p cs := by
  intro d F y hF hy
  have hf := hF.of_le hk
  have hf' : ContDiff ℝ 1 F := hf.of_le (by exact_mod_cast Nat.le_add_left 1 p)
  obtain ⟨D,hs⟩ := substitution_exists hc hf (y 0)
  have hn := (bound hc).2.1
  have ha := step_series hn hf' hs cs
  have hb := exact_series hn hf' hy hs
  unfold Matches at ha hb
  have he (h : ℝ) : series D (run (force table) cs).z h = series D exactR h :=
    Finset.sum_congr rfl fun i _ => by rw [ht i.val i.isLt]
  refine (ha.sub hb).congr_left fun t => ?_
  rw [he]
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

theorem one_step_iff (hc : (p,n,r) ∈ cuts)
    (hk : ((p+1 : ℕ) : WithTop ℕ∞) ≤ k) (cs : List (ℝ × ℝ)) :
    OneStep k p cs ↔ ∀ j ∈ keep n, (run (force table) cs).z j = exactR j :=
  ⟨fun h => necessary_retained hc h.local_order,
    fun ht => sufficient hc ((order_reduction (bound hc).2.2.1 cs).2.2.mp ht) hk⟩

theorem one_step_trees (hc : (p,n,r) ∈ cuts)
    (hk : ((p+1 : ℕ) : WithTop ℕ∞) ≤ k) (cs : List (ℝ × ℝ)) :
    OneStep k p cs ↔ ∀ t : Tree, vertices t ≤ p →
      (run treeForce cs).z t = 1 / (factorial t : ℝ) :=
  (one_step_iff hc hk cs).trans (tree_reduction hc cs).2.2

theorem smooth_order (hc : (p,n,r) ∈ cuts) (cs : List (ℝ × ℝ)) :
    OneStep ∞ p cs ↔ ∀ t : Tree, vertices t ≤ p →
      (run treeForce cs).z t = 1 / (factorial t : ℝ) :=
  one_step_trees hc (WithTop.coe_le_coe.mpr
    (show ((p+1 : ℕ) : ℕ∞) ≤ ⊤ from le_top)) cs

#print axioms one_step_iff
#print axioms smooth_order
end
end Williamson.Certificate.Sufficiency

namespace Boxes.Validated
open Williamson Williamson.Certificate.Sufficiency
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1800000

/-- An unconditional classical order certificate for the unique
coefficient vector in each active cube, with stability and regularity. -/
theorem exact_classical_order {m : Method} (hm : m ∈ tables) :
    ∃! v, v ∈ cube m ∧ OneStep ∞ m.order (stages m v) ∧
      (¬ OneStep ∞ (m.order+1) (stages m v)) ∧ AxisStable m v ∧
      ∃ L : Space (dim m) ≃L[ℝ] Space (dim m),
        HasFDerivAt (G m) (L : Space (dim m) →L[ℝ] Space (dim m)) v := by
  obtain ⟨⟨v,⟨hv,hg⟩,uniq⟩,hreg⟩ := verified_root hm
  have iff_order (w : Space (dim m)) : OneStep ∞ m.order (stages m w) ↔ G m w = 0 :=
    (smooth_order (table_cut hm) _).trans (meets_order hm w).symm
  refine ⟨v,⟨hv,(iff_order v).mpr hg,fun h => no_next_local hm hv _ h.local_order,
    boxed_stability hm (box_contains hv) hg,hreg v hv⟩,?_⟩
  exact fun w hw => uniq w ⟨hw.1,(iff_order w).mp hw.2.1⟩

#print axioms exact_classical_order
end
end Boxes.Validated
