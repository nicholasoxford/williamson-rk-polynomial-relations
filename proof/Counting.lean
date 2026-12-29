import Reductions
namespace Williamson.Certificate

/-- Coefficients of the truncated forest product. Each child type of
    weight d multiplies the product by the geometric series in X^d.
    Ascending updates allow arbitrarily many copies of that type. -/
def countTrees (n : Nat) : List Nat := Id.run do
  let mut c := (Array.replicate (n+1) 0).set! 0 1
  let mut totals := #[]
  let mut sum := 0
  for d in [1:n+1] do
    let count := c[d-1]!
    sum := sum + count
    totals := totals.push sum
    for _ in [:count] do
      for k in [d:n] do
        c := c.set! k (c[k]! + c[k-d]!)
  return totals.toList

theorem forest_counts : countTrees 11 = counts.map Prod.fst := by native_decide
#print axioms forest_counts
end Williamson.Certificate
