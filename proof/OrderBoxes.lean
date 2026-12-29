import TableOrder
import TreeRoots

/-!
One fixed 85-dimensional polynomial ODE witnesses failure of the next order
throughout all five cubes. The next chain coordinate has a strictly positive
error coefficient. The same test problem characterizes the five isolated roots.
-/
namespace Boxes.Validated
open Williamson Williamson.Certificate Williamson.Certificate.Enumeration
open Williamson.Certificate.Necessity
noncomputable section
set_option maxHeartbeats 1600000
attribute [local irreducible] Boxes.scale

variable {m : Method} {v : Space (dim m)}

theorem test_iff_root (hm : m ∈ tables) (v : Space (dim m)) :
    TestOrder m.order 85 (stages m v) ↔ G m v = 0 := by
  have hl : ntrees m ≤ 85 := by unfold ntrees; split <;> decide
  rw [wider_test (table_cut hm) hl (by decide), test_iff_trees (table_cut hm)]
  exact (meets_order hm v).symm

/-- The selected next chain lies inside the same 85-coordinate test
for either order. Its degree follows from the certified prefix boundaries. -/
def nextIndex (m : Method) : Fin 85 := ⟨chain m, by unfold chain; split <;> decide⟩

theorem next_weight (hm : m ∈ tables) : wt (nextIndex m).val = m.order + 1 := by
  have h5 := (bound (p := 5) (n := 17) (r := 17) (by decide)).2.2.2
  have h6 := (bound (p := 6) (n := 37) (r := 35) (by decide)).2.2.2
  have h7 := (bound (p := 7) (n := 85) (r := 76) (by decide)).2.2.2
  change wt (chain m) = m.order + 1
  unfold chain
  rcases (checks hm).2.1 with h|h
  · rw [h, if_neg (by decide)]
    have lo := h5 36 (by decide)
    have hi := h6 36 (by decide)
    omega
  · rw [h, if_pos rfl]
    have lo := h6 84 (by decide)
    have hi := h7 84 (by decide)
    omega

/-- Strictly signed error, with its exact h dependence, at every point of
each active cube. No root or order hypothesis is needed here. -/
theorem chain_error (hm : m ∈ tables) (hv : v ∈ cube m) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : ℝ,
      advance (stages m v) (field 85) 0 h (nextIndex m) - path 85 h (nextIndex m) =
        h ^ (m.order + 1) * c := by
  refine ⟨error m (chain m) v, ?_, ?_⟩
  · have h := (error_ok (box_contains hv) (j := chain m) (nextIndex m).isLt).1.1
    have hp : (0 : ℝ) < (errorJ (runJ m radius) (chain m)).val.lo := by
      exact_mod_cast (checks hm).2.2.2.2.1
    apply lt_of_mul_lt_mul_right _ positive.le
    rw [zero_mul]
    exact hp.trans_le h
  · intro h
    rw [Necessity.error (by decide), next_weight hm, sub_eq_add_neg]
    rfl

theorem no_next_test (hm : m ∈ tables) (hv : v ∈ cube m) :
    ¬ TestOrder (m.order + 1) 85 (stages m v) := by
  obtain ⟨c,hc,e⟩ := chain_error hm hv
  intro ho
  exact hc.ne' (coefficient_zero le_rfl ((ho (nextIndex m)).congr_left e))

theorem no_next_local (hm : m ∈ tables) (hv : v ∈ cube m) (k : WithTop ℕ∞) :
    ¬ LocalOrder k (m.order + 1) (stages m v) :=
  fun ho => no_next_test hm hv (test_of_local ho (by decide))

/-- This equivalence concerns the single test ODE. It yields a necessary
order condition for general smooth ODEs. -/
theorem exact_test_order (hm : m ∈ tables) :
    ∃! v, v ∈ cube m ∧ TestOrder m.order 85 (stages m v) ∧
      (¬ TestOrder (m.order + 1) 85 (stages m v)) ∧ AxisStable m v := by
  obtain ⟨⟨v,⟨hv,hg⟩,uniq⟩,_⟩ := verified_root hm
  exact ⟨v,⟨hv, (test_iff_root hm v).mpr hg,
    no_next_test hm hv, boxed_stability hm (box_contains hv) hg⟩,
    fun w hw => uniq w ⟨hw.1,(test_iff_root hm w).mp hw.2.1⟩⟩

#print axioms chain_error
#print axioms no_next_local
#print axioms exact_test_order
end
end Boxes.Validated
