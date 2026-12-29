import RankJet
import RankValues
import Analysis
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Williamson.Rank
open Certificate
noncomputable section
set_option maxHeartbeats 1200000
variable {r n d : ℕ}

theorem cast_nz (D : Matrix (Fin r) (Fin r) ℤ)
    (h : (D.map (fun z => (z : F))).det ≠ 0) :
    (D.map (fun z => (z : ℝ))).det ≠ 0 := by
  rw [← Int.cast_det] at h ⊢
  have hi : D.det ≠ 0 := fun he => h (by rw [he, Int.cast_zero])
  exact_mod_cast hi

theorem inverse_derivative {f : Space r → Space r} (D : Matrix (Fin r) (Fin r) ℤ)
    (der : HasStrictFDerivAt f (ContinuousLinearMap.pi (fun i => lin (D i))) 0)
    (h : (D.map (fun z => (z : F))).det ≠ 0) :
    ∃ L : Space r ≃L[ℝ] Space r,
      HasStrictFDerivAt f (L : Space r →L[ℝ] Space r) 0 := by
  let A := D.map (fun z => (z : ℝ))
  let e := A.toLinearEquiv' (A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr (cast_nz D h)))
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  convert der using 1
  ext x i
  change (e : Module.End ℝ (Space r)) x i = lin (D i) x
  rw [show (e : Module.End ℝ (Space r)) = A.toLin' from Matrix.toLinearEquiv'_apply A _]
  rw [Matrix.toLin'_apply, lin_apply]
  rfl

/-- The real map slices the original recurrence in r coefficient
directions. A successful residue test proves a nonsingular derivative
of this map without relying on external rank calculations. -/
theorem certified_derivative {T : Children} {rows : Array ℕ}
    (h : certifies T n r rows d = true) :
    ∃ L : Space r ≃L[ℝ] Space r, HasStrictFDerivAt
      (slice T rows (inputs ((r+2)/2))) (L : Space r →L[ℝ] Space r) 0 := by
  simp only [certifies, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hclosed, hr⟩, hrows⟩, hpos⟩, hlt⟩, hres⟩ := h
  have closed : ∀ i < n, ∀ j ∈ kids T i, j < n := by
    intro i hi j hj
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp hclosed i (List.mem_range.mpr hi)) j hj)
  have sel : ∀ i : Fin r, rows[i.val]?.getD 0 < n := by
    intro i
    have hi : i.val < rows.size := hr.symm ▸ i.isLt
    rw [Array.getElem?_eq_getElem hi, Option.getD_some]
    exact of_decide_eq_true (Array.all_eq_true.mp hrows _ hi)
  obtain ⟨D, der, he⟩ := jac_ok closed sel (inputs ((r+2)/2))
  refine inverse_derivative D der ?_
  rw [← he]
  unfold residue at hres
  have hh := gauss_sound _ _ (ne_of_eq_of_ne hres hpos.ne')
  rw [hres, Nat.cast_one, one_mul] at hh
  rw [← hh]
  intro hz
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hval
  exact hpos.ne' hval

/-- The concrete coefficients form a Williamson method for every real
perturbation: the stage count is fixed and A₁ vanishes identically. -/
abbrev Method (s : ℕ) := {cs : List (ℝ × ℝ) // cs.length = s ∧ (cs.headD (0,0)).1 = 0}

def family (s : ℕ) (x : Space r) : Method s :=
  ⟨(inputs s).map (realInput x), by
    constructor
    · have ht (m i k : ℕ) : (inputs.go m i k).length = m := by
        induction m generalizing i k with
        | zero => rfl
        | succ m ih => simp [inputs.go, ih]
      rw [List.length_map]
      exact ht s 0 1
    · have hz : unitRow r 0 = 0 := by funext j; simp [unitRow]
      cases s with
      | zero => rfl
      | succ m =>
        change coeff 0 0 x = 0
        simp [coeff, hz, lin_apply]⟩

/-- Selected outputs as functions of genuine fixed-stage methods. -/
def weights (T : Children) (rows : Array ℕ) (r : ℕ) (i : Fin r)
    (cs : Method ((r+2)/2)) : ℝ :=
  (run (force T) cs.val).z (rows[i.val]?.getD 0)

theorem certified_independence {T : Children} {rows : Array ℕ}
    (h : certifies T n r rows d = true) :
    AlgebraicIndependent ℚ (weights T rows r) := by
  obtain ⟨L, der⟩ := certified_derivative h
  apply algebraicIndependent_iff.mpr
  intro P hp
  have inj := MvPolynomial.map_injective (σ := Fin r) (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  apply inj
  rw [map_zero]
  apply no_relation der
  intro u
  rw [MvPolynomial.eval_map]
  let e := Pi.evalAlgHom ℚ (fun _ : Method ((r+2)/2) => ℝ) (family ((r+2)/2) u)
  have he := congrArg e hp
  rw [MvPolynomial.comp_aeval_apply, map_zero, MvPolynomial.aeval_def] at he
  exact he

theorem retained_witness (h : (n,r) ∈ counts) :
    ∃ d, certifies table n r (keep n).toArray d = true := by
  rw [← dimensions, List.mem_map] at h
  obtain ⟨⟨⟨n',r'⟩,d⟩, hw, he⟩ := h
  change (n',r') = (n,r) at he
  cases he
  exact ⟨d, List.all_eq_true.mp all_ranks _ hw⟩

theorem retained_derivative (h : (n,r) ∈ counts) :
    ∃ L : Space r ≃L[ℝ] Space r, HasStrictFDerivAt
      (slice table (keep n).toArray (inputs ((r+2)/2))) (L : Space r →L[ℝ] Space r) 0 :=
  certified_derivative (retained_witness h).choose_spec

/-- Every truncation has independent retained coordinates already at
the stage count prescribed by dimension. -/
theorem retained_independent (h : (n,r) ∈ counts) :
    AlgebraicIndependent ℚ (weights table (keep n).toArray r) :=
  certified_independence (retained_witness h).choose_spec

theorem independent_eleven :
    AlgebraicIndependent ℚ (weights table (keep 3047).toArray 1808) :=
  retained_independent (n := 3047) (r := 1808) (by decide)

#check retained_independent
#check independent_eleven
#eval witnesses
#print axioms certified_independence
#print axioms retained_derivative
#print axioms retained_independent
#print axioms independent_eleven

end
end Williamson.Rank
