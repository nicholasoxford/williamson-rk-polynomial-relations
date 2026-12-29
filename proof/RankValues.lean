import RankKernel
import Reductions

namespace Williamson.Rank
open Certificate

/-- Each entry gives ((table length, minor size), predicted determinant residue). -/
def witnesses : List ((Nat × Nat) × Nat) :=
  [((1,1),1), ((2,2),999834), ((4,4),738747), ((8,8),243541),
   ((17,17),994029), ((37,35),65026), ((85,76),453425), ((200,164),725057),
   ((486,362),422355), ((1205,803),843338), ((3047,1808),363845)]

def certifies (T : Children) (n r : Nat) (rows : Array Nat) (d : Nat) : Bool :=
  (List.range n).all (fun i => (kids T i).all (fun j => j < n)) &&
  (rows.size == r) && rows.all (fun j => j < n) &&
  decide (0 < d) && decide (d < modulus) && (residue T n r rows == d)

def check (w : (Nat × Nat) × Nat) :=
  certifies table w.1.1 w.1.2 (keep w.1.1).toArray w.2

theorem dimensions : witnesses.map Prod.fst = counts := by decide

/-- Evaluation in Lean, including the selected rows, pivot tests and each
determinant. This finite computation trusts the Lean native backend. -/
theorem all_ranks : witnesses.all check = true := by native_decide

#print axioms all_ranks
end Williamson.Rank
