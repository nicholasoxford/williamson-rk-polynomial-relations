import TreeRoots

/-!
The coefficient B₁ + A₂ B₂ stays strictly below −4/1000 on every certified
active cube. The calculation uses the same outward intervals as the order
checks, with the active and fixed coordinates selected by the method data.
-/
namespace Boxes.Validated
noncomputable section
attribute [local irreducible] scale

def blocker (cs : List (ℝ × ℝ)) : ℝ :=
  (cs[0]?.getD (0,0)).2 + (cs[1]?.getD (0,0)).1 * (cs[1]?.getD (0,0)).2

private def blockerI (m : Method) : I :=
  (pairJ m radius 0).2.val + (pairJ m radius 1).1.val * (pairJ m radius 1).2.val

private theorem checked_blocker {m : Method} (hm : m ∈ tables) :
    3 ≤ steps m ∧ 1000 * (blockerI m).hi < -4 * scale := by
  have h : tables.all (fun a =>
      decide (3 ≤ steps a ∧ 1000 * (blockerI a).hi < -4 * scale)) = true := by
    native_decide
  exact of_decide_eq_true (List.all_eq_true.mp h m hm)

theorem stages_length_three (m : Method) (hm : m ∈ tables) (v : Space (dim m)) :
    3 ≤ (stages m v).length := by
  rw [stages_length]
  exact (checked_blocker hm).1

theorem blocker_negative {m : Method} (hm : m ∈ tables) {v : Space (dim m)}
    (hv : v ∈ cube m) : blocker (stages m v) < -(4 : ℝ) / 1000 := by
  obtain ⟨hlen,hb⟩ := checked_blocker hm
  have hget (j : ℕ) (hj : j < steps m) :
      (stages m v)[j]?.getD (0,0) = pair m v j := by
    rw [List.getElem?_eq_getElem (hj.trans_eq (stages_length m v).symm),
      Option.getD_some, stages_get m v hj]
    rfl
  have h0 := covers_pair (box_contains hv) 0
  have h1 := covers_pair (box_contains hv) 1
  have h : Holds (blockerI m) (blocker (stages m v)) := by
    rw [blocker, hget 0 (by omega), hget 1 (by omega)]
    exact holds_add h0.2.1 (holds_mul h1.1.1 h1.2.1)
  have hbr : (1000 : ℝ) * (blockerI m).hi < -4 * (scale : ℝ) := by exact_mod_cast hb
  apply lt_of_mul_lt_mul_right _ positive.le
  linarith only [h.2,hbr]

theorem separated {m : Method} (hm : m ∈ tables) {v : Space (dim m)} (hv : v ∈ cube m) :
    (4 : ℝ) / 1000 < |blocker (stages m v)| := by
  apply lt_of_lt_of_le _ (neg_le_abs _)
  have h := blocker_negative hm hv
  linarith

#print axioms stages_length_three
#print axioms blocker_negative
#print axioms separated
end
end Boxes.Validated
