import Shear
import ShearSeparation

/-!
The coefficient obstruction tests only the displayed order of stages and
the two specified shear conversions. No inference about other realizations
of a given numerical update is made.
-/
namespace Boxes.Validated
open Williamson.Shear
noncomputable section

theorem shear_blocker_zero (ds : List ℝ) (hn : Nonzero ds) (hl : 3 ≤ ds.length) :
    blocker (coefficients ds) = 0 ∧ blocker (averaged ds) = 0 := by
  match ds with
  | [] => simp at hl
  | [_] => simp at hl
  | [_, _] => simp at hl
  | a :: b :: c :: tail =>
    have hb : b ≠ 0 := hn b (by simp)
    constructor <;> change a + (-a / b) * b = 0 <;>
      rw [div_mul_cancel₀ _ hb, add_neg_cancel]

theorem distinct_from_direct_shears {m : Method} (hm : m ∈ tables)
    {v : Space (dim m)} (hv : v ∈ cube m) (ds : List ℝ) (hn : Nonzero ds) :
    stages m v ≠ coefficients ds ∧ stages m v ≠ averaged ds := by
  have hne : blocker (stages m v) ≠ 0 := by
    intro h
    have hsep := separated hm hv
    rw [h, abs_zero] at hsep
    norm_num at hsep
  have hl := stages_length_three m hm v
  constructor
  · intro h
    rw [h, length_coefficients] at hl
    exact hne ((congrArg blocker h).trans (shear_blocker_zero ds hn hl).1)
  · intro h
    rw [h, length_averaged] at hl
    exact hne ((congrArg blocker h).trans (shear_blocker_zero ds hn hl).2)

#print axioms shear_blocker_zero
#print axioms distinct_from_direct_shears
end
end Boxes.Validated
