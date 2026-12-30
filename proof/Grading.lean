import Composition

/-!
Grading of the homogeneous tree equations, propagation of the first
unmatched grade, and reversal of a composition of symmetric factors.
These arguments work at arbitrary order and with arbitrary real step sizes.
-/
namespace Williamson.Composition
open Certificate.Enumeration
noncomputable section

private def dilate (h : ℝ) (x : W) : W := fun t => h ^ vertices t * x t

private def dilatePair (h : ℝ) (q : Pair) : Pair := (dilate h q.1, dilate h q.2)

private theorem dilate_children (h : ℝ) (x : W) (ts : List Tree) :
    childrenProduct (dilate h x) ts =
      h ^ (ts.map vertices).sum * childrenProduct x ts := by
  induction ts with
  | nil => simp [childrenProduct]
  | cons t ts ih =>
    simp only [childrenProduct, List.foldr_cons, List.map_cons, List.sum_cons, pow_add] at ih ⊢
    rw [ih, dilate]
    ring

private theorem dilate_force (h a : ℝ) (x : W) (t : Tree) :
    h * a * treeForce (dilate h x) t = h ^ vertices t * (a * treeForce x t) := by
  cases t with
  | node ts =>
    rw [treeForce, treeForce, dilate_children, vertices, pow_add, pow_one]
    ring

private theorem dilate_kick (h a : ℝ) (q : Pair) :
    kick (h*a) (dilatePair h q) = dilatePair h (kick a q) := by
  apply Prod.ext
  · funext t
    change h ^ vertices t * q.1 t + h * a * treeForce (dilate h q.2) t =
      h ^ vertices t * (q.1 t + a * treeForce q.2 t)
    rw [dilate_force, mul_add]
  · rfl

private theorem dilate_drift (h a : ℝ) (q : Pair) :
    drift (h*a) (dilatePair h q) = dilatePair h (drift a q) := by
  apply Prod.ext
  · rfl
  · funext t
    change h ^ vertices t * q.2 t + h * a * treeForce (dilate h q.1) t =
      h ^ vertices t * (q.2 t + a * treeForce q.1 t)
    rw [dilate_force, mul_add]

private theorem dilate_strang (h a : ℝ) (q : Pair) :
    strang (h*a) (dilatePair h q) = dilatePair h (strang a q) := by
  rw [strang, strang, mul_div_assoc, dilate_kick, dilate_drift, dilate_kick]

private theorem dilate_walk (ds : List ℝ) (h : ℝ) (q : Pair) :
    walk ds h (dilatePair h q) = dilatePair h (walk ds 1 q) := by
  induction ds generalizing q with
  | nil => rfl
  | cons a ds ih =>
    change walk ds h (strang (h*a) (dilatePair h q)) =
      dilatePair h (walk ds 1 (strang (1*a) q))
    rw [one_mul, dilate_strang, ih]

/-- At the origin each tree error is a pure monomial in the step size. -/
theorem scale_defect (ds : List ℝ) (h : ℝ) (b : Bool) (t : Tree) :
    coord b (walk ds h (diag 0)) t - exactAt h t = h ^ vertices t * defect ds b t := by
  have hz : dilatePair h (diag 0) = diag 0 := by
    rw [diag_zero]
    have e : dilate h (fun _ => 0) = fun _ => 0 := by
      funext u
      rw [dilate, mul_zero]
    simp only [dilatePair, e]
  have he := dilate_walk ds h (diag 0)
  rw [hz] at he
  have hc (q : Pair) : coord b (dilatePair h q) t = h ^ vertices t * coord b q t := by
    cases b <;> rfl
  rw [he, hc, defect, mul_sub, exactAt, exactAt, one_pow, ← mul_div_assoc, mul_one]

private def Agree (p : ℕ) (q r : Pair) : Prop :=
  ∀ (b : Bool) (u : Tree), vertices u ≤ p → coord b q u = coord b r u

private def Preserves (p : ℕ) (q r q' r' : Pair) : Prop :=
  ∀ (b : Bool) (t : Tree), vertices t ≤ p + 1 →
    coord b q' t - coord b r' t = coord b q t - coord b r t

variable {p : ℕ} {q r : Pair}

private theorem still_agree {q' r' : Pair} (he : Agree p q r)
    (hp : Preserves p q r q' r') : Agree p q' r' := by
  intro b t ht
  apply sub_eq_zero.mp
  rw [hp b t (Nat.le_succ_of_le ht), he b t ht, sub_self]

private theorem force_agrees {x y : W}
    (he : ∀ u : Tree, vertices u ≤ p → x u = y u) (t : Tree) (ht : vertices t ≤ p + 1) :
    treeForce x t = treeForce y t := by
  cases t with
  | node ts =>
    rw [vertices] at ht
    rw [treeForce, treeForce]
    induction ts with
    | nil => rfl
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons] at ht
      change childrenProduct x us * x u = childrenProduct y us * y u
      rw [ih (by omega), he u (by omega)]

private theorem preserve_kick (a : ℝ) (he : Agree p q r) :
    Preserves p q r (kick a q) (kick a r) := by
  intro b t ht
  cases b with
  | false => rfl
  | true =>
    change q.1 t + a * treeForce q.2 t - (r.1 t + a * treeForce r.2 t) = q.1 t - r.1 t
    rw [force_agrees (x := q.2) (y := r.2) (he false) t ht, add_sub_add_right_eq_sub]

private theorem preserve_drift (a : ℝ) (he : Agree p q r) :
    Preserves p q r (drift a q) (drift a r) := by
  intro b t ht
  cases b with
  | true => rfl
  | false =>
    change q.2 t + a * treeForce q.1 t - (r.2 t + a * treeForce r.1 t) = q.2 t - r.2 t
    rw [force_agrees (x := q.1) (y := r.1) (he true) t ht, add_sub_add_right_eq_sub]

private theorem preserve_strang (a : ℝ) (he : Agree p q r) :
    Preserves p q r (strang a q) (strang a r) := by
  have h₁ := preserve_kick (a/2) he
  have e₁ := still_agree he h₁
  have h₂ := preserve_drift a e₁
  have h₃ := preserve_kick (a/2) (still_agree e₁ h₂)
  intro b t ht
  exact (h₃ b t ht).trans ((h₂ b t ht).trans (h₁ b t ht))

/-- Through the first unmatched grade, the initial difference is unchanged.
The force at that grade uses only the lower grades. -/
theorem propagate (ds : List ℝ) (h : ℝ) {q r : Pair} {p : ℕ}
    (he : ∀ (b : Bool) (u : Tree), vertices u ≤ p → coord b q u = coord b r u)
    (b : Bool) (t : Tree) (ht : vertices t ≤ p+1) :
    coord b (walk ds h q) t - coord b (walk ds h r) t = coord b q t - coord b r t := by
  induction ds generalizing q r with
  | nil => rfl
  | cons a ds ih =>
    have hs := preserve_strang (h*a) (p := p) (q := q) (r := r) he
    exact (ih (still_agree he hs)).trans (hs b t ht)

private theorem undo_kick (h : ℝ) (q : Pair) : kick (-h) (kick h q) = q := by
  apply Prod.ext
  · funext t
    simp only [kick]
    ring
  · rfl

private theorem undo_drift (h : ℝ) (q : Pair) : drift (-h) (drift h q) = q := by
  apply Prod.ext
  · rfl
  · funext t
    simp only [drift]
    ring

private theorem undo_strang (h : ℝ) (q : Pair) : strang (-h) (strang h q) = q := by
  rw [strang, strang, neg_div, undo_kick, undo_drift, undo_kick]

/-- The reverse sequence at the negated step size is the exact inverse. -/
theorem reverse_walk (ds : List ℝ) (h : ℝ) (q : Pair) :
    walk ds.reverse (-h) (walk ds h q) = q := by
  induction ds generalizing q with
  | nil => rfl
  | cons a ds ih =>
    have last (z : Pair) : walk (ds.reverse ++ [a]) (-h) z =
        strang ((-h)*a) (walk ds.reverse (-h) z) := by
      rw [walk, List.foldl_append]
      rfl
    rw [List.reverse_cons, last]
    change strang ((-h)*a) (walk ds.reverse (-h) (walk ds h (strang (h*a) q))) = q
    rw [ih, neg_mul, undo_strang]

#print axioms scale_defect
#print axioms propagate
#print axioms reverse_walk
end
end Williamson.Composition
