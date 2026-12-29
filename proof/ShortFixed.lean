import ShortBase
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Exact rational size tests for polynomial maps on a unit cube.
The weighted coefficient sum bounds both the value and the Lipschitz
constant in the sup norm. The nonvanishing test allows several constant
terms, combining them before taking their absolute value.
-/
namespace Williamson.Short
open Metric Set
open scoped NNReal
set_option maxHeartbeats 1000000

private def weight (p : P) : ℚ :=
  (p.map fun t => |t.2| * ((t.1.length : ℚ) + 1)).sum

def small (p : P) : Bool := decide (weight p < 1 / 2)

private def constantPart (p : P) : ℚ :=
  (p.map fun t => if t.1 = [] then t.2 else 0).sum

private def remainderBound (p : P) : ℚ :=
  (p.map fun t => if t.1 = [] then 0 else |t.2|).sum

def apart (p : P) : Bool := decide (remainderBound p < |constantPart p|)

variable {d : ℕ} {x y : Fin d → ℝ}

private theorem coord_le (x : Fin d → ℝ) (j : ℕ) : |coord x j| ≤ ‖x‖ := by
  unfold coord
  split
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _
  · rw [abs_zero]
    exact norm_nonneg _

private theorem coord_lip (x y : Fin d → ℝ) (j : ℕ) :
    |coord x j - coord y j| ≤ ‖x - y‖ := by
  have h : coord x j - coord y j = coord (x-y) j := by
    unfold coord
    split <;> simp
  rw [h]
  exact coord_le _ _

private theorem mon_le (hx : ‖x‖ ≤ 1) (l : List ℕ) :
    |(l.map (coord x)).prod| ≤ 1 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, abs_mul]
    exact mul_le_one₀ ((coord_le _ _).trans hx) (abs_nonneg _) ih

private theorem mon_lip (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (l : List ℕ) :
    |(l.map (coord x)).prod - (l.map (coord y)).prod| ≤
      (l.length : ℝ) * ‖x-y‖ := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ]
    let a := (l.map (coord x)).prod
    let b := (l.map (coord y)).prod
    change |coord x j * a - coord y j * b| ≤ _
    rw [show coord x j * a - coord y j * b =
      coord x j * (a - b) + (coord x j - coord y j) * b by ring, add_mul, one_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    apply add_le_add
    · exact (mul_le_of_le_one_left (abs_nonneg _) ((coord_le _ _).trans hx)).trans ih
    · exact (mul_le_of_le_one_right (abs_nonneg _) (mon_le hy l)).trans (coord_lip _ _ _)

private theorem eval_cons (z : ℕ → ℝ) (l : List ℕ) (c : ℚ) (p : P) :
    value z ((l,c) :: p) = (c : ℝ) * (l.map z).prod + value z p := by
  simp only [value, List.map_cons, List.sum_cons]

private theorem weight_cons (l : List ℕ) (c : ℚ) (p : P) :
    (weight ((l,c) :: p) : ℝ) = |(c : ℝ)| * ((l.length : ℝ) + 1) + weight p := by
  simp only [weight, List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul, Rat.cast_abs,
    Rat.cast_one, Rat.cast_natCast]

private theorem value_le (hx : ‖x‖ ≤ 1) (p : P) :
    |value (coord x) p| ≤ (weight p : ℝ) := by
  induction p with
  | nil => simp [value, weight]
  | cons t p ih =>
    obtain ⟨l,c⟩ := t
    rw [eval_cons, weight_cons]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((mon_le hx l).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
        (abs_nonneg _)) ih

private theorem value_lip (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (p : P) :
    |value (coord x) p - value (coord y) p| ≤ (weight p : ℝ) * ‖x-y‖ := by
  induction p with
  | nil => simp [value, weight]
  | cons t p ih =>
    obtain ⟨l,c⟩ := t
    rw [eval_cons, eval_cons, weight_cons, add_sub_add_comm, ← mul_sub, add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul, mul_assoc]
    apply add_le_add _ ih
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (mon_lip hx hy l).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

private theorem remainder_le (hx : ‖x‖ ≤ 1) (p : P) :
    |value (coord x) p - (constantPart p : ℝ)| ≤ (remainderBound p : ℝ) := by
  induction p with
  | nil => simp [value, constantPart, remainderBound]
  | cons t p ih =>
    obtain ⟨l,c⟩ := t
    rw [eval_cons]
    cases l with
    | nil =>
      simpa [constantPart, remainderBound] using ih
    | cons j l =>
      have e := (abs_add_le ((c : ℝ) * ((j :: l).map (coord x)).prod)
          (value (coord x) p - (constantPart p : ℝ))).trans
        (add_le_add (show |(c : ℝ) * ((j :: l).map (coord x)).prod| ≤ |(c : ℝ)| by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (mon_le hx _)) ih)
      simpa [constantPart, remainderBound, add_sub_assoc] using e

theorem apart_sound {p : P} (h : apart p = true) {d : ℕ} {x : Fin d → ℝ}
    (hx : ‖x‖ ≤ 1) : value (coord x) p ≠ 0 := by
  have hs : remainderBound p < |constantPart p| := of_decide_eq_true h
  have hr : (remainderBound p : ℝ) < |(constantPart p : ℝ)| := by exact_mod_cast hs
  intro he
  have ha := remainder_le hx p
  rw [he, zero_sub, abs_neg] at ha
  exact (not_lt_of_ge ha) hr

/-- The map is a contraction of the closed unit cube into itself. -/
theorem unique_fixed {d : ℕ} (T : Fin d → P) (h : ∀ i, small (T i) = true) :
    ∃! x : Fin d → ℝ, ‖x‖ ≤ 1 ∧ ∀ i, x i = value (coord x) (T i) := by
  let F : (Fin d → ℝ) → Fin d → ℝ := fun x i => value (coord x) (T i)
  let S := closedBall (0 : Fin d → ℝ) 1
  let K : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hK : K < 1 := NNReal.coe_lt_coe.mp (by change (1 : ℝ)/2 < 1; norm_num)
  have size (i : Fin d) : (weight (T i) : ℝ) ≤ K := by
    have e : weight (T i) < 1/2 := of_decide_eq_true (h i)
    change _ ≤ (1 : ℝ)/2
    have hcast : (weight (T i) : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast e.le
    simpa using hcast
  have mem (x : Fin d → ℝ) : x ∈ S ↔ ‖x‖ ≤ 1 := by
    rw [show S = closedBall (0 : Fin d → ℝ) 1 from rfl, mem_closedBall, dist_zero_right]
  have inside : MapsTo F S S := by
    intro x hx
    apply (mem _).mpr
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (value_le ((mem x).mp hx) (T i)).trans
      ((size i).trans (NNReal.coe_le_coe.mpr hK.le))
  have lip : LipschitzOnWith K F S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _))).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (value_lip ((mem x).mp hx) ((mem y).mp hy) (T i)).trans
      (mul_le_mul_of_nonneg_right (size i) (norm_nonneg _))
  have con : ContractingWith K (inside.restrict F S S) := by
    refine ⟨hK,LipschitzWith.of_dist_le_mul ?_⟩
    exact fun a b => lip.dist_le_mul a a.property b b.property
  have start : (0 : Fin d → ℝ) ∈ S := mem_closedBall_self zero_le_one
  obtain ⟨x,hx,hf,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete inside con start (edist_ne_top _ _)
  refine ⟨x,⟨(mem _).mp hx,fun i => congrFun hf.symm i⟩,?_⟩
  rintro y ⟨hy,he⟩
  have hf' : F y = y := (funext he).symm
  have e : (⟨y,(mem y).mpr hy⟩ : S) = ⟨x,hx⟩ :=
    con.fixedPoint_unique' (Subtype.ext hf') (Subtype.ext hf)
  exact congrArg Subtype.val e

theorem exists_fixed {d : ℕ} (T : Fin d → P) (h : ∀ i, small (T i) = true) :
    ∃ x : Fin d → ℝ, ‖x‖ ≤ 1 ∧ ∀ i, x i = value (coord x) (T i) :=
  (unique_fixed T h).exists

#print axioms unique_fixed
#print axioms exists_fixed
#print axioms apart_sound
end Williamson.Short
