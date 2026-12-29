import ClassicalOrder
import ShortChecks

/-!
Thirteen and fourteen stages suffice for exact classical order six. The
certificates instantiate the averaged 2N-S6 and sevenfold Strang examples
in Section 7. These are earlier constructions. No minimality is asserted.
-/
namespace Williamson.Short
open Certificate Certificate.Enumeration Certificate.Necessity Certificate.Sufficiency
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1800000

def Realization (s : ℕ) : Prop :=
  ∃ cs : List (ℝ × ℝ), cs.length = s ∧ (cs.headD (0,0)).1 = 0 ∧
    OneStep ∞ 6 cs ∧ ¬ OneStep ∞ 7 cs

def validAt {d : ℕ} (avg : Bool) (w : Witness d) (x : Fin d → ℝ) : Prop :=
  let ds := w.ds.map (value (coord x))
  Shear.Nonzero ds ∧ OneStep ∞ 6 (scheme avg ds) ∧ ¬ OneStep ∞ 7 (scheme avg ds)

theorem existence {d : ℕ} {avg : Bool} {w : Witness d} (hc : verifyShort avg w) :
    ∃ x : Fin d → ℝ, ‖x‖ ≤ 1 ∧ validAt avg w x := by
  simp only [verifyShort,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨ha,hb⟩,hf⟩,ht⟩ := hc
  obtain ⟨x,hx,hfix⟩ := exists_fixed w.T fun i =>
    List.all_eq_true.mp ha i (List.mem_finRange i)
  let ds := w.ds.map (value (coord x))
  let cs := scheme avg ds
  have hn : Shear.Nonzero ds := by
    intro t h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact apart_sound (List.all_eq_true.mp hb p hp) hx
  have h6 : ∀ j < 37, (run (force table) cs).z j = exactR j := by
    intro j hj
    exact (result_sound avg w.ds (coord x) hn j (.inl hj)).symm.trans (targets ht hfix j hj)
  have h7 : (run (force table) cs).z 84 ≠ exactR 84 := by
    have he := apart_sound hf hx
    rw [residual_eval] at he
    intro eq
    exact he (sub_eq_zero.mpr ((result_sound avg w.ds (coord x) hn 84 (.inr rfl)).trans eq))
  have c6 : (6,37,35) ∈ cuts := by decide
  have c7 : (7,85,76) ∈ cuts := by decide
  refine ⟨x,hx,hn,?_,?_⟩
  · apply (smooth_order c6 cs).mpr
    exact (test_iff_trees c6 cs).mp ((test_iff_full c6 cs).mpr h6)
  · intro h
    have hall := (test_iff_full c7 cs).mp
      ((test_iff_trees c7 cs).mpr ((smooth_order c7 cs).mp h))
    exact h7 (hall 84 (by decide))

theorem realization {d : ℕ} {avg : Bool} {w : Witness d} (hc : verifyShort avg w) :
    Realization w.ds.length := by
  obtain ⟨x,_,_,hx,hy⟩ := existence hc
  let ds := w.ds.map (value (coord x))
  exact ⟨scheme avg ds,(length_scheme avg ds).trans (List.length_map _),
    first_zero avg ds,hx,hy⟩

theorem order_six_thirteen : Realization 13 := size13 ▸ realization check13
theorem order_six_fourteen : Realization 14 := size14 ▸ realization check14

theorem shorter_methods : Realization 13 ∧ Realization 14 :=
  ⟨order_six_thirteen,order_six_fourteen⟩

#print axioms existence
#print axioms shorter_methods
end
end Williamson.Short
