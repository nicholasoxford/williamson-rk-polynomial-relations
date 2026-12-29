import BoxEvaluator
import Endpoints
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace Boxes.Validated
open Williamson.Certificate
noncomputable section
set_option maxHeartbeats 1200000
attribute [local irreducible] scale

abbrev Space (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

theorem vec_ofFn {α : Type} (f : Fin d → α) (i : Fin d) : (Vector.ofFn f)[i] = f i :=
  Vector.getElem_ofFn (f := f) i.isLt

theorem vec_replicate {α : Type} (x : α) (i : Fin d) : (Vector.replicate d x)[i] = x :=
  Vector.getElem_replicate (a := x) i.isLt

theorem holds_zero : Holds 0 0 := by
  simpa using holds_point 0

theorem holds_one : Holds 1 1 := by
  simpa [div_self positive.ne'] using holds_point scale

def lin (a : Space d) : Space d →L[ℝ] ℝ :=
  ∑ j, a j • ContinuousLinearMap.proj j

theorem lin_apply (a x : Space d) : lin a x = ∑ j, a j * x j := by
  simp [lin, ContinuousLinearMap.sum_apply]

/-- The enclosures apply simultaneously to the value and a genuine
Fréchet derivative on the active coordinates. -/
def Covers (u : Space d) (f : Space d → ℝ) (x : J d) : Prop :=
  Holds x.val (f u) ∧ ∃ a : Space d, HasFDerivAt f (lin a) u ∧
    ∀ j : Fin d, Holds x.grad[j] (a j)

variable {u : Space d} {f g : Space d → ℝ} {x y : J d}

theorem covers_const {a : ℝ} {v : I} (h : Holds v a) :
    Covers u (fun _ => a) (constJ d v) := by
  refine ⟨h, 0, ?_, ?_⟩
  · have hz : lin (0 : Space d) = 0 := by ext; simp [lin_apply]
    rw [hz]
    exact hasFDerivAt_const _ _
  · intro j
    simp only [constJ, vec_replicate, Pi.zero_apply]
    exact holds_zero

theorem Covers.add (hf : Covers u f x) (hg : Covers u g y) :
    Covers u (fun v => f v + g v) (addJ x y) := by
  obtain ⟨vf, a, ha, da⟩ := hf
  obtain ⟨vg, b, hb, db⟩ := hg
  refine ⟨holds_add vf vg, a+b, ?_, ?_⟩
  · convert ha.fun_add hb using 1
    ext v
    simp [lin_apply, add_mul, Finset.sum_add_distrib]
  · intro j
    simp only [addJ, vec_ofFn, Pi.add_apply]
    exact holds_add (da j) (db j)

theorem Covers.mul (hf : Covers u f x) (hg : Covers u g y) :
    Covers u (fun v => f v * g v) (mulJ x y) := by
  obtain ⟨vf, a, ha, da⟩ := hf
  obtain ⟨vg, b, hb, db⟩ := hg
  refine ⟨holds_mul vf vg, fun j => f u * b j + g u * a j, ?_, ?_⟩
  · convert ha.fun_mul hb using 1
    ext v
    simp [lin_apply, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_mul]
  · intro j
    simp only [mulJ, vec_ofFn]
    exact holds_add (holds_mul vf (db j)) (holds_mul vg (da j))

theorem covers_mon (z : Space d → Nat → ℝ) (a : Nat → J d) (l : List Nat)
    (h : ∀ i ∈ l, Covers u (fun v => z v i) (a i)) :
    Covers u (fun v => mon (z v) l) (monJ a l) := by
  induction l with
  | nil => simpa [mon, monJ] using (covers_const (u := u) holds_one)
  | cons i is ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simpa only [mon, List.map_cons, List.prod_cons, monJ] using hi.mul ht

def InBox (u : Space d) (w : ℤ) := ∀ j, |u j| * scale ≤ (w : ℝ)

def coeff (m : Method) (k : ℕ) (v : Space (dim m)) :=
  let a := (center m k : ℝ) / scale
  match direction m k with
  | none => a
  | some i => a + v i

def pair (m : Method) (v : Space (dim m)) (i : ℕ) : ℝ × ℝ :=
  (if i = 0 then 0 else coeff m (steps m + i - 1) v, coeff m i v)

theorem holds_var (c w : ℤ) {x : ℝ} (h : |x| * scale ≤ (w : ℝ)) :
    Holds ⟨c-w,c+w⟩ ((c : ℝ)/scale + x) := by
  rw [← abs_of_pos positive, ← abs_mul, abs_le] at h
  simp only [Holds, Int.cast_sub, Int.cast_add, add_mul, div_mul_cancel₀ _ positive.ne']
  constructor <;> linarith

theorem covers_var {m : Method} {w : ℤ} {v : Space (dim m)} (h : InBox v w) (k : ℕ) :
    Covers v (coeff m k) (varJ m w k) := by
  unfold coeff varJ
  dsimp only
  cases direction m k with
  | none => exact covers_const (holds_point _)
  | some i =>
    refine ⟨holds_var _ _ (h i), fun j => if i = j then 1 else 0, ?_, ?_⟩
    · have hd := (hasFDerivAt_const (𝕜 := ℝ) ((center m k : ℝ)/scale) v).fun_add
        (hasFDerivAt_apply (𝕜 := ℝ) i v)
      convert hd using 1
      ext z
      simp [lin_apply, ite_mul]
    · intro j
      simp only [vec_ofFn]
      split
      · exact holds_one
      · exact holds_zero

theorem covers_pair {m : Method} {w : ℤ} {v : Space (dim m)} (h : InBox v w) (i : ℕ) :
    Covers v (fun y => (pair m y i).1) (pairJ m w i).1 ∧
    Covers v (fun y => (pair m y i).2) (pairJ m w i).2 := by
  refine ⟨?_, covers_var h i⟩
  by_cases hi : i = 0
  · simp only [pair, pairJ, if_pos hi]
    exact covers_const holds_zero
  · simp only [pair, pairJ, if_neg hi]
    exact covers_var h _

#print axioms covers_pair
end
end Boxes.Validated
