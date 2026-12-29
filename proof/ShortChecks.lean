import ShortRelations
import ShortFlow
import ShortFixed

/-! Verify the two scaled contraction certificates. Compute the terminal
array once for each method, including the order-seven chain. -/
namespace Williamson.Short

def verifyShort {d : ℕ} (avg : Bool) (w : Witness d) : Bool :=
  let out := outputPolys avg w.ds
  (List.finRange d).all (fun i => small (w.T i)) &&
    w.ds.all apart && apart (residual out 84) && relationsOK w out

theorem check14 : verifyShort false fourteen = true := by native_decide
theorem check13 : verifyShort true thirteen = true := by native_decide

#print axioms check14
#print axioms check13
end Williamson.Short
