import Enumeration
import RegularRoots
import BoxStability

/-! Existence, exact order in the elementary-weight sense and stability for
all five active cubes. No residual or Jacobian bound enters as a hypothesis. -/
namespace Boxes.Validated
open Williamson Williamson.Certificate Williamson.Certificate.Enumeration Metric
noncomputable section
set_option maxHeartbeats 2000000

variable {m : Method}

def OrderAtLeast (p : ℕ) (cs : List (ℝ × ℝ)) : Prop :=
  ∀ t : Tree, vertices t ≤ p → (run treeForce cs).z t = 1 / (factorial t : ℝ)

def cube (m : Method) := closedBall (0 : Space (dim m)) ((10:ℝ)^78 / 10^120)

theorem table_cut (hm : m ∈ tables) : (m.order, ntrees m, dim m) ∈ cuts := by
  have hc : tables.all (fun a => decide ((a.order,ntrees a,dim a) ∈ cuts)) = true := by
    native_decide
  exact of_decide_eq_true (List.all_eq_true.mp hc _ hm)

theorem meets_order (hm : m ∈ tables) (v : Space (dim m)) :
    G m v = 0 ↔ OrderAtLeast m.order (stages m v) := by
  rw [satisfies_iff hm v]
  exact (order_reduction (checks hm).2.2.1 (stages m v)).2.2.symm.trans
    (tree_reduction (table_cut hm) (stages m v)).2.2

theorem next_fails (hm : m ∈ tables) {v : Space (dim m)} (hv : v ∈ cube m) :
    ¬ OrderAtLeast (m.order+1) (stages m v) := by
  intro he
  have hc : tables.all (fun a => decide (chain a < 3047 ∧ wt (chain a) = a.order+1
      ∧ a.order + 1 ≤ 11)) = true := by native_decide
  have data : chain m < 3047 ∧ wt (chain m) = m.order+1 ∧ m.order + 1 ≤ 11 :=
    of_decide_eq_true (List.all_eq_true.mp hc _ hm)
  obtain ⟨hi,hw,hb⟩ := data
  obtain ⟨_,hr,ht,_⟩ := Williamson.Certificate.Enumeration.row hi
  have ht' := (ht.trans hw).le
  have wrong := (target (stages m v) (ht'.trans hb)).mp (he _ ht')
  rw [hr] at wrong
  exact chain_fails hm (box_contains hv) wrong

/-- In each active cube just one vector attains the tree targets. It fails
the next order, has an invertible reduced derivative and passes both axes. -/
theorem exact_tree_order (hm : m ∈ tables) :
    ∃! v, v ∈ cube m ∧ OrderAtLeast m.order (stages m v) ∧
      (¬ OrderAtLeast (m.order+1) (stages m v)) ∧ AxisStable m v ∧
      ∃ L : Space (dim m) ≃L[ℝ] Space (dim m),
        HasFDerivAt (G m) (L : Space (dim m) →L[ℝ] Space (dim m)) v := by
  obtain ⟨⟨v,⟨hv,hg⟩,uniq⟩,hreg⟩ := verified_root hm
  refine ⟨v,⟨hv,(meets_order hm v).mp hg,next_fails hm hv,
    boxed_stability hm (box_contains hv) hg,hreg v hv⟩,?_⟩
  exact fun w hw => uniq w ⟨hw.1,(meets_order hm w).mpr hw.2.1⟩

#print axioms exact_tree_order
end
end Boxes.Validated
