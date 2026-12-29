import Enumeration
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
A single finite triangular polynomial test system for every certified order cut.
Its coordinates are the table rows. The field and the exact solution are defined
without reference to any choice of Runge--Kutta coefficients.
-/
namespace Williamson.Certificate.Necessity
open Enumeration
noncomputable section
set_option maxHeartbeats 1500000

variable {p n r : ℕ}

theorem child_lt {i j : ℕ} (hi : i < 3047) (hj : j ∈ kids table i) : j < i := by
  have h := table_valid
  simp only [shapeOK, Bool.and_eq_true] at h
  have hs := eq_of_beq h.1.1
  have e := List.all_eq_true.mp h.1.2 i (List.mem_range.mpr (hs.symm ▸ hi))
  simp only [Bool.and_eq_true] at e
  exact of_decide_eq_true (List.all_eq_true.mp e.1.2 j hj)

theorem weight_eq {i : ℕ} (hi : i < 3047) :
    wt i = 1 + ((kids table i).map wt).sum := by
  obtain ⟨_,hc,hv,_⟩ := row hi
  have ht : vertices (representative i) ≤ 11 := by
    rw [hv]
    exact ((bound (p := 11) (n := 3047) (r := 1808) (by decide)).2.2.2 i hi).mp hi
  cases he : representative i with
  | node ts =>
    rw [he] at hc hv ht
    have hperm := child_codes ts ht
    rw [hc] at hperm
    rw [(hperm.map wt).sum_eq, ← hv, vertices, List.map_map]
    have hall : ts.map (wt ∘ code) = ts.map vertices := by
      apply List.map_congr_left
      intro u hu
      have hu' : vertices u ∈ ts.map vertices := List.mem_map_of_mem hu
      have hs := List.single_le_sum (fun x _ => Nat.zero_le x) _ hu'
      rw [vertices] at ht
      exact (complete u (by omega)).2.1
    rw [hall]

theorem weight_pos {i : ℕ} (hi : i < 3047) : 0 < wt i := by
  rw [weight_eq hi]
  omega

theorem exact_inv (i : ℕ) : exactR i = (fac i : ℝ)⁻¹ := by
  change ((1 / (fac i : ℚ) : ℚ) : ℝ) = _
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div]

theorem exact_rate {i : ℕ} (hi : i < 3047) :
    (wt i : ℝ) * exactR i = force table exactR i := by
  have he : (wt i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (weight_pos hi).ne'
  rw [exact_inv, (row hi).1, Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ he]
  unfold branch force mon
  rw [Nat.cast_list_prod, List.prod_inv, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun j _ => (exact_inv j).symm)

/-- Extend finite coordinates for the existing table API. For n ≤ 3047 every
child of a valid index is already in range. -/
def extend (y : Fin n → ℝ) (j : ℕ) : ℝ := if h : j < n then y ⟨j,h⟩ else 0

def field (n : ℕ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  force table (extend y) i.val

theorem triangular (hn : n ≤ 3047) (i : Fin n) {x y : Fin n → ℝ}
    (h : ∀ j < i, x j = y j) : field n x i = field n y i := by
  unfold field force mon
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  have hj' := child_lt (i.isLt.trans_le hn) hj
  simp only [extend, dif_pos (hj'.trans i.isLt)]
  exact h ⟨j,hj'.trans i.isLt⟩ hj'

/-- An explicit multivariate monomial in each coordinate. The empty product
gives the constant component associated with the one-vertex tree. -/
def fieldPoly (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  ((kids table i.val).map (fun j =>
    if h : j < n then MvPolynomial.X (⟨j,h⟩ : Fin n) else 0)).prod

theorem field_polynomial (x : Fin n → ℝ) (i : Fin n) :
    MvPolynomial.eval x (fieldPoly i) = field n x i := by
  unfold fieldPoly field force mon
  rw [map_list_prod, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j _
  by_cases h : j < n <;> simp [extend, h]

theorem field_smooth (n : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (field n) := by
  apply contDiff_pi.mpr
  intro i
  unfold field force mon
  induction kids table i.val with
  | nil => exact contDiff_const
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons]
    apply ContDiff.mul _ ih
    by_cases h : j < n
    · simp only [extend, dif_pos h]
      exact contDiff_apply ℝ ℝ _
    · simp only [extend, dif_neg h]
      exact contDiff_const

/-- Weighted dilation and the exact path from zero. -/
def scale (n : ℕ) (t : ℝ) (z : ℕ → ℝ) (i : Fin n) : ℝ :=
  t ^ wt i.val * z i.val

def path (n : ℕ) (t : ℝ) := scale n t exactR

theorem scale_product (t : ℝ) (z : ℕ → ℝ) (js : List ℕ) :
    mon (fun j => t ^ wt j * z j) js =
      t ^ (js.map wt).sum * mon z js := by
  induction js with
  | nil => simp [mon]
  | cons j js ih =>
    simp only [mon, List.map_cons, List.sum_cons, List.prod_cons, pow_add] at ih ⊢
    rw [ih]
    ring

theorem field_scale (hn : n ≤ 3047) (t : ℝ) (z : ℕ → ℝ) (i : Fin n) :
    field n (scale n t z) i = t ^ (wt i.val - 1) * force table z i.val := by
  have hi := i.isLt.trans_le hn
  have e : wt i.val - 1 = ((kids table i.val).map wt).sum := by
    rw [weight_eq hi]
    omega
  unfold field force
  rw [e, ← scale_product]
  unfold mon
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  simp only [extend, dif_pos ((child_lt hi hj).trans i.isLt), scale]

theorem path_zero (hn : n ≤ 3047) : path n 0 = 0 := by
  funext i
  simp only [path, scale, zero_pow (weight_pos (i.isLt.trans_le hn)).ne',
    zero_mul, Pi.zero_apply]

theorem path_deriv (hn : n ≤ 3047) (t : ℝ) :
    HasDerivAt (path n) (field n (path n t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  unfold path
  rw [field_scale hn, ← exact_rate (i.isLt.trans_le hn)]
  rw [← mul_assoc, mul_comm (t ^ _)]
  exact (hasDerivAt_pow (wt i.val) t).mul_const (exactR i.val)

theorem path_smooth (n : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (path n) := by
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_id.pow (wt i.val)).mul contDiff_const

/-- Uniqueness for this initial value problem by induction over the triangular
system. Differentiability of a competing global solution suffices. -/
theorem path_unique (hn : n ≤ 3047) {y : ℝ → Fin n → ℝ} (h0 : y 0 = 0)
    (hy : ∀ t, HasDerivAt y (field n (y t)) t) : y = path n := by
  funext t i
  induction i using WellFoundedLT.induction generalizing t with
  | _ i ih =>
    have hd (s : ℝ) : HasDerivAt (fun u => y u i - path n u i) 0 s := by
      have e := (hasDerivAt_pi.mp (hy s) i).fun_sub
        (hasDerivAt_pi.mp (path_deriv hn s) i)
      rw [triangular hn i (x := y s) (y := path n s) (fun j hj => ih j hj s), sub_self] at e
      exact e
    have h := is_const_of_deriv_eq_zero
      (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    simpa only [h0, path_zero hn, sub_self, sub_eq_zero] using h

#print axioms triangular
#print axioms field_polynomial
#print axioms path_deriv
#print axioms path_unique
end
end Williamson.Certificate.Necessity
