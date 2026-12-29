import BoxEvaluator

namespace Boxes.Validated

theorem prefix_valid : tableCheck = true := by native_decide
theorem boxes_valid : tables.all check = true := by native_decide

#print axioms prefix_valid
#print axioms boxes_valid

end Boxes.Validated
