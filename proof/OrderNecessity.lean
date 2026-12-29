import TableOrder

/-!
A table-independent necessity theorem at arbitrary order. Fix one rooted tree
and collect its subtrees into a finite list closed under taking children.
Repetitions are harmless. A coordinate of the resulting polynomial system
isolates the chosen elementary weight. This proof uses no computed data.
-/
namespace Williamson.Certificate.Necessity
open Enumeration Filter Topology Asymptotics
noncomputable section
set_option maxHeartbeats 1100000

namespace Subtrees

/-- Each coordinate required by the product for a row also occurs as a row. -/
def Closed (xs : List Tree) : Prop :=
  ∀ ts, Tree.node ts ∈ xs → ∀ u ∈ ts, u ∈ xs

/-- One may take a list of length exactly equal to the vertex count.
The system therefore needs at most p coordinates for a tree of order ≤ p. -/
theorem collect (t : Tree) :
    ∃ xs : List Tree, Closed xs ∧ t ∈ xs ∧ xs.length = vertices t := by
  apply Tree.rec
    (motive_1 := fun u => ∃ xs : List Tree, Closed xs ∧ u ∈ xs ∧ xs.length = vertices u)
    (motive_2 := fun us => ∃ xs : List Tree, Closed xs ∧ (∀ u ∈ us, u ∈ xs) ∧
        xs.length = (us.map vertices).sum) _ _ _ t
  · rintro ts ⟨xs,hxs,hm,hl⟩
    refine ⟨Tree.node ts :: xs, ?_, List.mem_cons_self, ?_⟩
    · intro us hu u h
      apply List.mem_cons_of_mem
      rcases List.mem_cons.mp hu with he | he
      · cases he
        exact hm u h
      · exact hxs us he u h
    · rw [List.length_cons, hl, vertices, Nat.add_comm]
  · exact ⟨[], by simp [Closed]⟩
  · rintro t ts ⟨xs,hx,ht,lx⟩ ⟨ys,hy,hs,ly⟩
    refine ⟨xs ++ ys, ?_, ?_, ?_⟩
    · intro us hu u h
      rcases List.mem_append.mp hu with e | e
      · exact List.mem_append_left _ (hx us e u h)
      · exact List.mem_append_right _ (hy us e u h)
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | h
      · exact List.mem_append_left _ ht
      · exact List.mem_append_right _ (hs u h)
    · rw [List.length_append, lx, ly, List.map_cons, List.sum_cons]

abbrev Vec (xs : List Tree) := Fin xs.length → ℝ

variable {xs : List Tree}

/-- Choose a coordinate for each required subtree. -/
def read (xs : List Tree) (y : Vec xs) (t : Tree) : ℝ := by
  classical
  exact if h : t ∈ xs then y (List.mem_iff_get.mp h).choose else 0

def rhs (xs : List Tree) (y : Vec xs) (i : Fin xs.length) :=
  treeForce (read xs y) (xs.get i)

def variablePoly (xs : List Tree) (t : Tree) : MvPolynomial (Fin xs.length) ℝ := by
  classical
  exact if h : t ∈ xs then MvPolynomial.X (List.mem_iff_get.mp h).choose else 0

def poly (xs : List Tree) (i : Fin xs.length) :=
  match xs.get i with
  | .node ts => ts.foldr (fun t acc => acc * variablePoly xs t) 1

theorem polynomial (xs : List Tree) (y : Vec xs) (i : Fin xs.length) :
    MvPolynomial.eval y (poly xs i) = rhs xs y i := by
  classical
  unfold poly rhs
  cases xs.get i with
  | node ts =>
    rw [treeForce]
    induction ts with
    | nil => exact map_one _
    | cons t ts ih =>
      simp only [childrenProduct, List.foldr_cons, map_mul] at ih ⊢
      rw [ih]
      by_cases h : t ∈ xs <;> simp [variablePoly, read, h]

theorem smooth (xs : List Tree) {k : WithTop ℕ∞} : ContDiff ℝ k (rhs xs) := by
  classical
  apply contDiff_pi.mpr
  intro i
  unfold rhs
  cases xs.get i with
  | node ts =>
    rw [show (fun y : Vec xs => treeForce (read xs y) (.node ts)) =
      fun y => childrenProduct (read xs y) ts from rfl]
    induction ts with
    | nil => exact contDiff_const
    | cons t ts ih =>
      change ContDiff ℝ k (fun y : Vec xs => childrenProduct (read xs y) ts * read xs y t)
      apply ContDiff.mul ih
      by_cases h : t ∈ xs
      · simp only [read, dif_pos h]
        exact contDiff_apply ℝ ℝ _
      · simp only [read, dif_neg h]
        exact contDiff_const

def pull (xs : List Tree) (a : ℝ) (z : Tree → ℝ) (i : Fin xs.length) : ℝ :=
  a ^ vertices (xs.get i) * z (xs.get i)

theorem recover (a : ℝ) (z : Tree → ℝ) {t : Tree} (ht : t ∈ xs) :
    read xs (pull xs a z) t = a ^ vertices t * z t := by
  classical
  rw [read, dif_pos ht, pull, (List.mem_iff_get.mp ht).choose_spec]

theorem rhs_pull (hc : Closed xs) (a : ℝ) (z : Tree → ℝ) (i : Fin xs.length) :
    rhs xs (pull xs a z) i =
      a ^ (vertices (xs.get i) - 1) * treeForce z (xs.get i) := by
  have hi : xs.get i ∈ xs := List.get_mem _ _
  unfold rhs
  cases he : xs.get i with
  | node ts =>
    rw [he] at hi
    have hm := hc ts hi
    clear he hi
    rw [treeForce, treeForce, vertices, Nat.add_sub_cancel_left]
    induction ts with
    | nil => simp [childrenProduct]
    | cons t ts ih =>
      have ht := hm t List.mem_cons_self
      have e := ih (fun u hu => hm u (List.mem_cons_of_mem _ hu))
      simp only [childrenProduct, List.foldr_cons, List.map_cons, List.sum_cons,
        pow_add] at e ⊢
      rw [e, recover a z ht]
      ring

theorem pos (t : Tree) : 0 < vertices t := by
  cases t
  rw [vertices]
  omega

def target (t : Tree) : ℝ := 1 / (factorial t : ℝ)

theorem rate (t : Tree) : (vertices t : ℝ) * target t = treeForce target t := by
  cases t with
  | node ts =>
    have hp : (vertices (.node ts) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos _).ne'
    rw [target, factorial, Nat.cast_mul, one_div, mul_inv, mul_inv_cancel_left₀ hp, treeForce]
    clear hp
    induction ts with
    | nil => simp [childrenProduct]
    | cons u us ih =>
      simp only [childrenProduct, List.foldr_cons, List.map_cons, List.prod_cons,
        Nat.cast_mul, mul_inv_rev] at ih ⊢
      rw [ih, target, one_div]

def solution (xs : List Tree) (a : ℝ) := pull xs a target

theorem initial (xs : List Tree) : solution xs 0 = 0 := by
  funext i
  rw [solution, pull, zero_pow (pos _).ne', zero_mul, Pi.zero_apply]

theorem ode (hc : Closed xs) (a : ℝ) :
    HasDerivAt (solution xs) (rhs xs (solution xs a)) a := by
  apply hasDerivAt_pi.mpr
  intro i
  unfold solution
  rw [rhs_pull hc, ← rate, ← mul_assoc, mul_comm (a ^ _)]
  exact (hasDerivAt_pow _ a).mul_const _

def liftState (xs : List Tree) (h : ℝ) (s : State Tree ℝ) : State (Fin xs.length) ℝ :=
  ⟨pull xs h s.z, pull xs h s.v⟩

theorem lift_zero (xs : List Tree) (h : ℝ) : liftState xs h zero = zero := by
  simp [liftState, zero]
  funext i
  simp [pull]

theorem lift_stage (hc : Closed xs) (h : ℝ) (s : State Tree ℝ) (ab : ℝ × ℝ) :
    stage (fun y i => h * rhs xs y i) (liftState xs h s) ab =
      liftState xs h (stage treeForce s ab) := by
  have e (i : Fin xs.length) :
      h * rhs xs (pull xs h s.z) i =
        h ^ vertices (xs.get i) * treeForce s.z (xs.get i) := by
    rw [rhs_pull hc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel
      (show 1 ≤ vertices (xs.get i) from pos _)]
  unfold liftState stage
  apply congrArg₂ State.mk
  all_goals
    funext i
    dsimp only
    rw [e]
    unfold pull
    ring

theorem scaled_error (hc : Closed xs) (cs : List (ℝ × ℝ)) (h : ℝ)
    (i : Fin xs.length) :
    advance cs (rhs xs) 0 h i - solution xs h i =
      h ^ vertices (xs.get i) * ((run treeForce cs).z (xs.get i) - target (xs.get i)) := by
  have e (s : State Tree ℝ) :
      cs.foldl (stage (fun y i => h * rhs xs y i)) (liftState xs h s) =
        liftState xs h (cs.foldl (stage treeForce) s) := by
    induction cs generalizing s with
    | nil => rfl
    | cons ab cs ih => rw [List.foldl_cons, List.foldl_cons, lift_stage hc, ih]
  have h0 := e zero
  rw [lift_zero] at h0
  change (cs.foldl (stage (fun y i => h * rhs xs y i)) zero).z i - _ = _
  rw [h0, mul_sub]
  rfl

end Subtrees

/-- A polynomial witness of dimension equal to the size of the chosen tree.
It is independent of the coefficients and of the step size. -/
theorem witness (t : Tree) :
    ∃ (n : ℕ) (F : (Fin n → ℝ) → Fin n → ℝ) (y : ℝ → Fin n → ℝ) (i : Fin n),
      n = vertices t ∧
      (∃ P : Fin n → MvPolynomial (Fin n) ℝ, ∀ z j, MvPolynomial.eval z (P j) = F z j) ∧
      (∀ k : WithTop ℕ∞, ContDiff ℝ k F) ∧ y 0 = 0 ∧
      (∀ a, HasDerivAt y (F (y a)) a) ∧
      ∀ (cs : List (ℝ × ℝ)) (h : ℝ),
        advance cs F 0 h i - y h i =
          h ^ vertices t * ((run treeForce cs).z t - 1 / (factorial t : ℝ)) := by
  obtain ⟨xs,hc,ht,hl⟩ := Subtrees.collect t
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ht
  refine ⟨xs.length, Subtrees.rhs xs, Subtrees.solution xs, i, hl,
    ⟨Subtrees.poly xs, Subtrees.polynomial xs⟩, fun _ => Subtrees.smooth xs,
    Subtrees.initial xs, Subtrees.ode hc, ?_⟩
  intro cs h
  rw [Subtrees.scaled_error hc, hi]
  rfl

/-- Necessity at every order, with no degree limit and no computational axiom. -/
theorem necessary_all {k : WithTop ℕ∞} {p : ℕ} {cs : List (ℝ × ℝ)}
    (ho : LocalOrder k p cs) (t : Tree) (ht : vertices t ≤ p) :
    (run treeForce cs).z t = 1 / (factorial t : ℝ) := by
  obtain ⟨n,F,y,i,_,_,hF,h0,hy,e⟩ := witness t
  have h := ho n F y (hF k) (Eventually.of_forall hy)
  rw [h0] at h
  have hc : (fun a => advance cs F 0 a i - y a i) =o[𝓝[>] 0] (fun a => a ^ p) := by
    apply IsLittleO.of_bound
    intro c hpos
    filter_upwards [h.bound hpos] with a ha
    exact (norm_le_pi_norm (advance cs F 0 a - y a) i).trans ha
  exact sub_eq_zero.mp (coefficient_zero ht (hc.congr_left (e cs)))

#print axioms witness
#print axioms necessary_all
end
end Williamson.Certificate.Necessity
