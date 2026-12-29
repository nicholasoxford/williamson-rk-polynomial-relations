import AxisCertificates
import Endpoints

/-! A pure recurrence for the scalar power coefficients, together with a
fixed-point interval evaluator and agreement with the five stored boxes. -/

namespace Williamson.Scalar
open Boxes

def stages (m : Method) := (m.xs.size + 1) / 2

def coeffBox (m : Method) (j : ℕ) : I :=
  let x := m.xs[j]?.getD 0
  let r := if m.active.contains j then radius else 0
  ⟨x - r, x + r⟩

def Admissible (m : Method) (x : ℕ → ℝ) : Prop := ∀ j, Holds (coeffBox m j) (x j)

theorem admissible_iff (m : Method) (x : ℕ → ℝ) :
    Admissible m x ↔ ∀ j, |x j - ((m.xs[j]?.getD 0 : ℤ) : ℝ) / scale| ≤
      ((if m.active.contains j then radius else 0 : ℤ) : ℝ) / scale := by
  unfold Admissible
  apply forall_congr'
  intro j
  rw [abs_le, ← neg_div, div_le_iff₀ positive, le_div_iff₀ positive,
    sub_mul, div_mul_cancel₀ _ positive.ne']
  simp only [Holds, coeffBox, Int.cast_sub, Int.cast_add]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

def mixA {R : Type} [OfNat R 0] (s : ℕ) (x : ℕ → R) (i : ℕ) :=
  if i = 0 then (0 : R) else x (s + i - 1)

/-- P and V in ascending powers. The scalar step starts at 1, with velocity 0. -/
def initial {R : Type} [OfNat R 0] [OfNat R 1] (j : ℕ) : R × R :=
  (if j = 0 then 1 else 0, 0)

def update {R : Type} [OfNat R 0] [OfNat R 1] [Add R] [Mul R]
    (a b : R) (old : ℕ → R × R) : ℕ → R × R
  | 0 => (1, 0)
  | k+1 =>
    let w := a * (old (k+1)).2 + (old k).1
    ((old (k+1)).1 + b * w, w)

noncomputable def coeffs (s : ℕ) (x : ℕ → ℝ) : ℕ → ℕ → ℝ × ℝ
  | 0 => initial
  | i+1 => update (mixA s x i) (x i) (coeffs s x i)

def read (a : Array (I × I)) (k : ℕ) := a[k]?.getD (0,0)

def cache (s : ℕ) (f : ℕ → I × I) := Array.ofFn fun i : Fin (s + 1) => f i

theorem read_cache {s k : ℕ} (f : ℕ → I × I) (hk : k ≤ s) :
    read (cache s f) k = f k := by
  simp [read, cache, Nat.lt_succ_of_le hk]

def boxes (m : Method) : ℕ → Array (I × I)
  | 0 => cache (stages m) initial
  | i+1 =>
    let old := boxes m i
    let x := coeffBox m
    cache (stages m) (update (mixA (stages m) x i) (x i) (read old))

def PairHolds (x : I × I) (y : ℝ × ℝ) := Holds x.1 y.1 ∧ Holds x.2 y.2

theorem holds_zero : Holds 0 0 := by
  change Holds (pt 0) 0
  simpa using holds_point 0

theorem holds_one : Holds 1 1 := by
  change Holds (pt scale) 1
  simpa only [div_self positive.ne'] using holds_point scale

theorem enclosure {m : Method} {x : ℕ → ℝ} (hx : Admissible m x) (i k : ℕ)
    (hk : k ≤ stages m) :
    PairHolds (read (boxes m i) k) (coeffs (stages m) x i k) := by
  induction i generalizing k with
  | zero =>
    rw [boxes, read_cache _ hk, coeffs]
    cases k with
    | zero => exact ⟨holds_one, holds_zero⟩
    | succ k => simpa [PairHolds, initial] using And.intro holds_zero holds_zero
  | succ i ih =>
    rw [boxes, read_cache _ hk, coeffs]
    cases k with
    | zero => exact ⟨holds_one, holds_zero⟩
    | succ k =>
      have ha : Holds (mixA (stages m) (coeffBox m) i) (mixA (stages m) x i) := by
        by_cases hi : i = 0
        · simpa [mixA, hi] using holds_zero
        · simpa [mixA, hi] using hx (stages m + i - 1)
      obtain ⟨h1,h2⟩ := ih (k+1) hk
      have hw := holds_add (holds_mul ha h2) (ih k (by omega)).1
      exact ⟨holds_add h1 (holds_mul (hx i) hw), hw⟩

def original (m : Method) (k : ℕ) := (polynomial m)[k]?.getD 0

def agrees (m : Method) : Bool :=
  let z := polynomial m
  let r := boxes m (stages m)
  z.size == stages m + 1 && (List.range (stages m + 1)).all fun k =>
    let p := z[k]?.getD 0
    let q := (read r k).1
    p.lo == q.lo && p.hi == q.hi

theorem box_checks : tables.all agrees = true := by native_decide

noncomputable def power (s : ℕ) (x : ℕ → ℝ) (k : ℕ) := (coeffs s x s k).1

theorem polynomial_enclosure (m : Method) (hm : m ∈ tables) {x : ℕ → ℝ} (hx : Admissible m x)
    (k : ℕ) (hk : k ≤ stages m) :
    Holds (original m k) (power (stages m) x k) := by
  have h := List.all_eq_true.mp box_checks m hm
  simp only [agrees, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hl,hu⟩ := h.2 k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have he := (enclosure hx (stages m) k hk).1
  unfold original Holds
  rw [hl,hu]
  exact he

#print axioms admissible_iff
#print axioms enclosure
#print axioms polynomial_enclosure
end Williamson.Scalar
