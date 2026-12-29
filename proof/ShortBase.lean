import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Sparse polynomials for the shear certificates. Each monomial is a list of
variable indices with multiplicity and a signed rational coefficient. -/
namespace Williamson.Short

abbrev P := List (List ℕ × ℚ)

noncomputable def value (x : ℕ → ℝ) (p : P) : ℝ :=
  (p.map fun t => (t.2 : ℝ) * (t.1.map x).prod).sum

noncomputable def coord {d : ℕ} (x : Fin d → ℝ) (j : ℕ) : ℝ :=
  if h : j < d then x ⟨j,h⟩ else 0

def constant (c : ℚ) : P := [([], c)]
def variableP (j : ℕ) : P := [([j],1)]

theorem value_constant (x : ℕ → ℝ) (c : ℚ) : value x (constant c) = (c : ℝ) := by
  simp [value,constant]

theorem value_variableP (x : ℕ → ℝ) (j : ℕ) : value x (variableP j) = x j := by
  simp [value,variableP]

end Williamson.Short
