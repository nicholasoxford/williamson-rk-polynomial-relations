import ShortBase
import Mathlib.Data.Rat.Cast.CharZero

/-!
Sparse arithmetic for stage polynomials. The soundness proofs require no
invariants on the input lists. They use invariance of evaluation under
permutation, both for the factors in a monomial and for the terms in a sum.
-/
namespace Williamson.Short

private abbrev Term := List ℕ × ℚ

/-- Skip merge sort on already ordered inputs, e.g. the arguments of repeated additions. -/
private def ordered {α : Type} (le : α → α → Bool) : List α → Bool
  | a :: b :: r => le a b && ordered le (b :: r)
  | _ => true

private def sort {α : Type} (le : α → α → Bool) (p : List α) : List α :=
  if ordered le p then p else p.mergeSort le

private def indexLE (a b : ℕ) : Bool := decide (a ≤ b)

private def termLE (a b : Term) : Bool := (compare a.1 b.1).isLE

private def factors (p : P) : P :=
  p.map fun t => (sort indexLE t.1, t.2)

private def emit (m : List ℕ) (a : ℚ) (p : P) : P :=
  if a = 0 then p else (m,a) :: p

private def push (p : P) (u : Term) : P :=
  match p with
  | [] => emit u.1 u.2 []
  | t :: r =>
    if t.1 = u.1 then emit t.1 (t.2 + u.2) r
    else emit u.1 u.2 (t :: r)

private def collect (p : P) : P := (p.foldl push []).reverse

private def normalize (p : P) : P := collect (sort termLE (factors p))

def plus (p q : P) : P :=
  collect ((sort termLE (factors p)).merge (sort termLE (factors q)) termLE)

private def termMul (t u : Term) : Term :=
  (t.1.merge u.1 indexLE, t.2 * u.2)

private def expand (p q : P) : P := p.flatMap fun t => q.map (termMul t)

def times (p q : P) : P :=
  collect (sort termLE (expand (factors p) (factors q)))

def same (p q : P) : Bool := normalize p == normalize q

private theorem sort_perm {α : Type} (le : α → α → Bool) (p : List α) :
    (sort le p).Perm p := by
  unfold sort
  split
  · exact List.Perm.refl p
  · exact List.mergeSort_perm p le

variable (x : ℕ → ℝ)

private noncomputable def evalTerm (t : Term) : ℝ := (t.2 : ℝ) * (t.1.map x).prod

private theorem value_cons (t : Term) (p : P) :
    value x (t :: p) = evalTerm x t + value x p := by
  simp [value, evalTerm]

private theorem value_append (p q : P) :
    value x (p ++ q) = value x p + value x q := by
  simp [value]

private theorem value_perm {p q : P} (h : p.Perm q) : value x p = value x q :=
  (h.map (evalTerm x)).sum_eq

private theorem value_factors (p : P) : value x (factors p) = value x p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [factors, List.map_cons, value_cons, value_cons, ← factors, ih]
    simp only [evalTerm, ((sort_perm indexLE t.1).map x).prod_eq]

private theorem value_emit (m : List ℕ) (a : ℚ) (p : P) :
    value x (emit m a p) = (a : ℝ) * (m.map x).prod + value x p := by
  by_cases h : a = 0
  · simp [emit,h]
  · simp [emit,h,value_cons,evalTerm]

private theorem value_push (p : P) (u : Term) :
    value x (push p u) = evalTerm x u + value x p := by
  cases p with
  | nil => exact value_emit x u.1 u.2 []
  | cons t r =>
    simp only [push]
    split
    · next h =>
      rw [value_emit, value_cons, Rat.cast_add, add_mul, add_comm (_ * _) (_ * _), add_assoc]
      simp only [evalTerm,h]
    · exact value_emit x u.1 u.2 (t :: r)

private theorem value_fold (p r : P) :
    value x (p.foldl push r) = value x p + value x r := by
  induction p generalizing r with
  | nil => simp [value]
  | cons t p ih =>
    rw [List.foldl_cons, ih, value_push, value_cons, add_left_comm, add_assoc]

private theorem value_collect (p : P) : value x (collect p) = value x p := by
  rw [collect, value_perm x (List.reverse_perm _), value_fold]
  simp [value]

private theorem value_normalize (p : P) : value x (normalize p) = value x p := by
  rw [normalize, value_collect, value_perm x (sort_perm _ _), value_factors]

theorem value_plus (p q : P) : value x (plus p q) = value x p + value x q := by
  rw [plus, value_collect, value_perm x (List.merge_perm_append termLE), value_append,
    value_perm x (sort_perm _ _), value_perm x (sort_perm _ _), value_factors, value_factors]

private theorem eval_termMul (t u : Term) :
    evalTerm x (termMul t u) = evalTerm x t * evalTerm x u := by
  have h := ((List.merge_perm_append indexLE (xs := t.1) (ys := u.1)).map x).prod_eq
  simp only [termMul, evalTerm, Rat.cast_mul, h, List.map_append, List.prod_append]
  exact mul_mul_mul_comm _ _ _ _

private theorem value_row (t : Term) (q : P) :
    value x (q.map (termMul t)) = evalTerm x t * value x q := by
  induction q with
  | nil => simp [value]
  | cons u q ih =>
    rw [List.map_cons, value_cons, value_cons, eval_termMul, ih, mul_add]

private theorem value_expand (p q : P) :
    value x (expand p q) = value x p * value x q := by
  unfold expand
  induction p with
  | nil => simp [value]
  | cons t p ih =>
    rw [List.flatMap_cons, value_append, value_row, ih, value_cons, add_mul]

theorem value_times (p q : P) : value x (times p q) = value x p * value x q := by
  rw [times, value_collect, value_perm x (sort_perm _ _), value_expand, value_factors, value_factors]

theorem same_sound {p q : P} (h : same p q = true) (x : ℕ → ℝ) : value x p = value x q := by
  rw [← value_normalize x p, ← value_normalize x q, show normalize p = normalize q from eq_of_beq h]

end Williamson.Short
