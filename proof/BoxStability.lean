import LowPowers
import ScalarSigns
import BoxRun

/-! Relate the power coefficients to the actual linear-chain trees in
the certificate table, and exclude the next chain condition. -/
namespace Williamson.Scalar
open Boxes Certificate

def chainIndex (j : ℕ) : ℕ := [0,0,1,3,7,16,36,84][j]?.getD 0

def count (p : ℕ) := if p = 5 then 17 else 37
def rankCount (p : ℕ) := if p = 5 then 17 else 35

def childCheck (k : ℕ) : Bool :=
  decide (kids table (chainIndex (k+1)) = if k = 0 then [] else [chainIndex k]) &&
    decide (exactQ (chainIndex (k+1)) = 1 / ((k+1).factorial : ℚ))

theorem chains : (List.range 7).all childCheck = true := by native_decide

theorem chain_spec (k : ℕ) (hk : k < 7) :
    kids table (chainIndex (k+1)) = (if k = 0 then [] else [chainIndex k]) ∧
    exactR (chainIndex (k+1)) = 1 / ((k+1).factorial : ℝ) := by
  have hc := List.all_eq_true.mp chains k (List.mem_range.mpr hk)
  simp only [childCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc.1, by simp [exactR, hc.2]⟩

noncomputable def stageList (s : ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  (List.range i).map fun j => (mixA s x j, x j)

theorem stageList_succ (s : ℕ) (x : ℕ → ℝ) (i : ℕ) :
    stageList s x (i + 1) = stageList s x i ++ [(mixA s x i, x i)] := by
  simp [stageList, List.range_succ]

theorem chain_tree (s : ℕ) (x : ℕ → ℝ) (i k : ℕ) (hk : k < 7) :
    coeffs s x i (k+1) =
      ((run (force table) (stageList s x i)).z (chainIndex (k+1)),
       (run (force table) (stageList s x i)).v (chainIndex (k+1))) := by
  induction i generalizing k with
  | zero => simp [coeffs, initial, run, stageList, zero]
  | succ i ih =>
    let r := run (force table) (stageList s x i)
    have hf : (coeffs s x i k).1 = force table r.z (chainIndex (k+1)) := by
      unfold force
      rw [(chain_spec k hk).1]
      cases k with
      | zero => simp [mon, show coeffs s x i 0 = (1,0) by cases i <;> rfl]
      | succ k =>
        rw [ih k (by omega)]
        simp [mon, r]
    have hu : run (force table) (stageList s x (i + 1)) =
        stage (force table) r (mixA s x i, x i) := by
      simp [stageList_succ, run, r]
    rw [hu, coeffs, update, ih k hk, hf]
    rfl

def shapeCheck (m : Method) : Bool :=
  decide (m.order ≤ 6) &&
    decide ((count m.order, rankCount m.order) ∈ counts) &&
    (List.range m.order).all (fun k => decide (chainIndex (k+1) < count m.order))

theorem shapeChecks : tables.all shapeCheck = true := by native_decide

/-- The system used in the paper, in the actual certificate table types. -/
def Meets (m : Method) (x : ℕ → ℝ) : Prop :=
  ∀ j ∈ keep (count m.order),
    (run (force table) (stageList (stages m) x (stages m))).z j = exactR j

theorem chain_of_meets (m : Method) (hm : m ∈ tables) {x : ℕ → ℝ} (ht : Meets m x) :
    Chain m.order (power (stages m) x) := by
  have hs := List.all_eq_true.mp shapeChecks m hm
  simp only [shapeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  have hall := (order_reduction hs.1.2 _).2.2.mp ht
  intro j hj
  cases j with
  | zero =>
    have h : coeffs (stages m) x (stages m) 0 = (1,0) := by
      generalize stages m = n
      cases n <;> rfl
    simp [power, h]
  | succ k =>
    have hk : k < 7 := by have := hs.1.1; omega
    have hi := hs.2 k (List.mem_range.mpr (by omega))
    rw [power, chain_tree _ _ _ k hk]
    exact (hall _ hi).trans (chain_spec k hk).2

def nextCheck (m : Method) :=
  let k := m.order + 1
  decide (k ≤ stages m) &&
    decide ((1 : ℚ) / (k.factorial : ℚ) < ((original m k).lo : ℚ) / (scale : ℚ))

theorem nextChecks : tables.all nextCheck = true := by native_decide

theorem next_defect (m : Method) (hm : m ∈ tables) {x : ℕ → ℝ} (hx : Admissible m x) :
    1 / ((m.order + 1).factorial : ℝ) < power (stages m) x (m.order + 1) := by
  have h := List.all_eq_true.mp nextChecks m hm
  simp only [nextCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have hh := (polynomial_enclosure m hm hx _ h.1).1
  have hq := (Rat.cast_lt (K := ℝ)).mpr h.2
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_intCast] at hq
  exact lt_of_lt_of_le hq ((div_le_iff₀ positive).mpr hh)

#print axioms chain_tree
#print axioms chain_of_meets
#print axioms next_defect
end Williamson.Scalar

/-! Absolute stability of the actual scalar two-register recurrence on
the certified axis intervals, conditional only on box membership and
the indicated reduced tree equations. -/

namespace Williamson.Scalar
open Boxes Finset Bernstein

def fields (m : Method) (imag : Bool) : Bool :=
  let r := build m imag
  let p := if imag then m.order else 0
  decide (p ≤ stages m) &&
    decide (r.exponent = if imag then p/2 + 1 else 1) &&
    decide (top (stages m) imag = r.exponent + r.degree) &&
    decide (r.endpoint = if imag then ((m.im : ℚ) / 100)^2 else (m.re : ℚ) / 100)

theorem fieldChecks : tables.all (fun m => fields m false && fields m true) = true := by
  native_decide

theorem parameters (m : Method) (hm : m ∈ tables) (imag : Bool) :
    let r := build m imag
    let p := if imag then m.order else 0
    p ≤ stages m ∧ (r.exponent = if imag then p/2 + 1 else 1) ∧
      top (stages m) imag = r.exponent + r.degree ∧
      (r.endpoint : ℝ) = if imag then ((m.im : ℝ) / 100)^2 else (m.re : ℝ) / 100 := by
  have h := List.all_eq_true.mp fieldChecks m hm
  have he : fields m imag = true := by
    cases imag
    · exact (Bool.and_eq_true _ _ |>.mp h).1
    · exact (Bool.and_eq_true _ _ |>.mp h).2
  simp only [fields, Bool.and_eq_true, decide_eq_true_eq] at he
  refine ⟨he.1.1.1,he.1.1.2,he.1.2,?_⟩
  rw [he.2]
  cases imag <;> simp

theorem norm_factor {s p e d : ℕ} (imag : Bool) {v : ℕ → ℝ}
    (hv : Chain p v) (hp : p ≤ s) (he : e = if imag then p/2 + 1 else 1)
    (hd : top s imag = e + d) (y : ℝ) :
    ‖stablePoly s v (frequency imag y)‖ ^ 2 - 1 =
      argument imag y ^ e * ∑ j ∈ range (d + 1), conv s imag v (j + e) * argument imag y ^ j := by
  rw [norm_sq_series, hd, Nat.add_assoc, sum_range_add, low_sum hv hp imag he, add_sub_cancel_left]
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [pow_add, Nat.add_comm e j]
  ring

theorem stable (m : Method) (hm : m ∈ tables) {x : ℕ → ℝ} (hx : Admissible m x)
    (imag : Bool) (hchain : Chain (if imag then m.order else 0) (power (stages m) x))
    {y : ℝ} (h0 : 0 ≤ argument imag y) (h1 : argument imag y ≤ (build m imag).endpoint) :
    let z := frequency imag y
    let a := (scalar (stages m) x z (stages m)).1
    ‖a‖ ≤ 1 ∧ (0 < argument imag y → ‖a‖ < 1) := by
  obtain ⟨hp,he,hd,_⟩ := parameters m hm imag
  have h := axis_of_factorization m hm hx imag h0 h1 (norm_factor imag hchain hp he hd y)
  dsimp only
  rw [scalar_polynomial]
  simpa only [abs_of_nonneg (norm_nonneg _)] using h

/-- The real-axis assertion needs no order equations. -/
theorem negative_real (m : Method) (hm : m ∈ tables) {x : ℕ → ℝ} (hx : Admissible m x)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ (m.re : ℝ) / 100) :
    let a := (scalar (stages m) x (-(u : ℂ)) (stages m)).1
    ‖a‖ ≤ 1 ∧ (0 < u → ‖a‖ < 1) := by
  have hc : Chain 0 (power (stages m) x) := by
    intro j hj
    have hz : j = 0 := by omega
    simp [hz, power, low_one]
  have h : u ≤ (build m false).endpoint := by
    rw [(parameters m hm false).2.2.2]
    exact hu'
  exact stable m hm hx false hc (y := u) hu h

/-- On the imaginary axis, the exact reduced tree equations give the
cancellations at zero. Rounded decimal centers need not satisfy them. -/
theorem imaginary (m : Method) (hm : m ∈ tables) {x : ℕ → ℝ} (hx : Admissible m x)
    (ht : Meets m x) {y : ℝ} (hy : |y| ≤ (m.im : ℝ) / 100) :
    let a := (scalar (stages m) x ((y : ℂ) * Complex.I) (stages m)).1
    ‖a‖ ≤ 1 ∧ (y ≠ 0 → ‖a‖ < 1) := by
  have h1 : y ^ 2 ≤ (build m true).endpoint := by
    rw [(parameters m hm true).2.2.2]
    change y ^ 2 ≤ ((m.im : ℝ) / 100)^2
    exact sq_le_sq.mpr (hy.trans (le_abs_self _))
  have h := stable m hm hx true (chain_of_meets m hm ht) (y := y) (sq_nonneg y) h1
  exact ⟨h.1, fun hn => h.2 (sq_pos_of_ne_zero hn)⟩

#print axioms norm_factor
#print axioms negative_real
#print axioms imaginary
end Williamson.Scalar

/-! The quantities used by the fixed-point proof supply the same stage list
and satisfy the coordinate and tree hypotheses of the stability theorem. -/

namespace Boxes.Validated
open Williamson
noncomputable section

def decoded (m : Method) (v : Space (dim m)) (k : ℕ) : ℝ := coeff m k v

theorem decoded_stages (m : Method) (v : Space (dim m)) :
    Scalar.stageList (steps m) (decoded m v) (steps m) = stages m v := rfl

theorem decoded_admissible {m : Method} {v : Space (dim m)} (hv : InBox v radius) :
    Scalar.Admissible m (decoded m v) := by
  apply (Scalar.admissible_iff _ _).mpr
  intro k
  cases hd : direction m k with
  | none =>
    simp only [decoded, coeff, hd, center, sub_self, abs_zero]
    apply div_nonneg _ positive.le
    split
    · exact_mod_cast (show (0 : ℤ) ≤ radius by unfold radius; positivity)
    · simp
  | some i =>
    have hki : m.active[i] = k := by
      unfold direction at hd
      have h := List.find?_some hd
      exact beq_iff_eq.mp h
    have hmem : m.active.contains k = true := by
      apply Array.contains_iff_mem.mpr
      rw [← hki]
      exact Array.getElem_mem i.isLt
    simp only [decoded, coeff, hd, center, add_sub_cancel_left, hmem, if_true]
    exact (le_div_iff₀ positive).mpr (hv i)

theorem decoded_meets {m : Method} (hm : m ∈ tables) {v : Space (dim m)} (hg : G m v = 0) :
    Scalar.Meets m (decoded m v) := by
  have hn : Scalar.count m.order = ntrees m := by
    rcases (checks hm).2.1 with h | h <;> simp [Scalar.count, ntrees, h]
  intro j hj
  have hlt : j < Scalar.count m.order := of_decide_eq_true (List.mem_filter.mp hj).2
  exact ((satisfies_iff hm v).mp hg) j (hn ▸ hlt)

/-- Scalar amplification for the stages in the box proof, at z = hλ. -/
def amplification (m : Method) (v : Space (dim m)) (z : ℂ) :=
  (Scalar.scalar (steps m) (decoded m v) z (steps m)).1

def AxisStable (m : Method) (v : Space (dim m)) : Prop :=
  (∀ u : ℝ, 0 ≤ u → u ≤ (m.re : ℝ)/100 →
    ‖amplification m v (-(u : ℂ))‖ ≤ 1 ∧ (0 < u → ‖amplification m v (-(u : ℂ))‖ < 1)) ∧
  (∀ y : ℝ, |y| ≤ (m.im : ℝ)/100 →
    ‖amplification m v (y * Complex.I)‖ ≤ 1 ∧ (y ≠ 0 → ‖amplification m v (y * Complex.I)‖ < 1))

theorem boxed_stability {m : Method} (hm : m ∈ tables) {v : Space (dim m)}
    (hv : InBox v radius) (hg : G m v = 0) : AxisStable m v := by
  have hx := decoded_admissible (m := m) hv
  have ht := decoded_meets hm hg
  constructor
  · intro u hu hl
    exact Scalar.negative_real m hm hx hu hl
  · intro y hy
    exact Scalar.imaginary m hm hx ht hy

#print axioms decoded_stages
#print axioms decoded_admissible
#print axioms boxed_stability

end
end Boxes.Validated
