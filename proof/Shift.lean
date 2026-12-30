import Composition
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Differentiating the exact initial state with respect to the initial time removes
one leaf, counted with multiplicity. Both shear updates preserve this rule.
Consequently exactness in lower orders makes the leading defect independent
of the initial time, for each of the two components separately.
-/
namespace Williamson.Composition
open Certificate.Enumeration
noncomputable section

/-- All single-leaf deletions in a forest, preserving the order of the
remaining children. The same forest can occur more than once. -/
private def prune : List Tree → List (List Tree)
  | [] => []
  | .node [] :: ts => (prune ts).map (.node [] :: ·) ++ [ts]
  | .node (u :: us) :: ts =>
    (prune ts).map (.node (u :: us) :: ·) ++
      (prune (u :: us)).map (fun vs => .node vs :: ts)
termination_by ts => sizeOf ts

private theorem prune_lt (ts us : List Tree) (h : us ∈ prune ts) :
    (us.map vertices).sum < (ts.map vertices).sum := by
  match ts with
  | [] => simp [prune] at h
  | .node [] :: rs =>
    rw [prune] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨vs,hv,rfl⟩ := List.mem_map.mp h
      have := prune_lt rs vs hv
      simp only [List.map_cons,List.sum_cons]
      omega
    · obtain rfl := List.mem_singleton.mp h
      simp [vertices]
  | .node (u :: vs) :: rs =>
    rw [prune] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨ws,hw,rfl⟩ := List.mem_map.mp h
      have := prune_lt rs ws hw
      simp only [List.map_cons,List.sum_cons]
      omega
    · obtain ⟨ws,hw,rfl⟩ := List.mem_map.mp h
      have := prune_lt (u :: vs) ws hw
      simp only [List.map_cons,List.sum_cons,vertices] at this ⊢
      omega
termination_by sizeOf ts

private def rowSum (z : W) (ts : List Tree) : ℝ :=
  ((prune ts).map fun us => z (.node us)).sum

private def slope (z : W) : W
  | .node [] => 1
  | .node (u :: us) => rowSum z (u :: us)

private theorem slope_congr {z w : W} (t : Tree)
    (h : ∀ u, vertices u < vertices t → z u = w u) : slope z t = slope w t := by
  match t with
  | .node [] => rfl
  | .node (u :: us) =>
    unfold slope rowSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro ts ht
    apply h
    rw [vertices, vertices]
    exact Nat.add_lt_add_left (prune_lt _ _ ht) 1

private theorem force_cons (z : W) (u : Tree) (us : List Tree) :
    rowSum (treeForce z) (u :: us) =
      rowSum (treeForce z) us * z u + childrenProduct z us * slope z u := by
  unfold rowSum
  match u with
  | .node [] =>
    rw [prune]
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, treeForce, childrenProduct,
      List.foldr_cons, List.sum_map_mul_right, slope, mul_one]
  | .node (v :: vs) =>
    rw [prune]
    simp only [List.map_append, List.map_map, Function.comp_def, List.sum_append, treeForce,
      childrenProduct, List.foldr_cons, List.sum_map_mul_right, List.sum_map_mul_left,
      slope, rowSum]

private theorem force_deriv (z : ℝ → W) (ts : List Tree) (s : ℝ)
    (h : ∀ u ∈ ts, HasDerivAt (fun r => z r u) (slope (z s) u) s) :
    HasDerivAt (fun r => childrenProduct (z r) ts) (rowSum (treeForce (z s)) ts) s := by
  induction ts with
  | nil =>
    simpa only [rowSum, prune, List.map_nil, List.sum_nil, childrenProduct, List.foldr_nil] using
      hasDerivAt_const s (1 : ℝ)
  | cons u us ih =>
    rw [force_cons]
    exact (ih (fun v hv => h v (List.mem_cons_of_mem _ hv))).mul (h _ List.mem_cons_self)

private theorem fixed_difference {f g v : ℝ → ℝ}
    (hf : ∀ r, HasDerivAt f (v r) r) (hg : ∀ r, HasDerivAt g (v r) r) (s : ℝ) :
    f s - g s = f 0 - g 0 := by
  have d (r : ℝ) : HasDerivAt (fun a => f a - g a) 0 r :=
    ((hf r).sub (hg r)).congr_deriv (sub_self _)
  exact is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt) (fun r => (d r).deriv) s 0

private theorem exact_product (s : ℝ) (ts : List Tree) :
    childrenProduct (exactAt s) ts = s ^ (ts.map vertices).sum / ((ts.map factorial).prod : ℝ) := by
  induction ts with
  | nil => simp [childrenProduct]
  | cons u us ih =>
    simp only [childrenProduct, List.foldr_cons, List.map_cons, List.sum_cons, List.prod_cons,
      Nat.cast_mul, pow_add] at ih ⊢
    rw [ih, exactAt, mul_comm (_ / _), div_mul_div_comm]

private theorem exact_ode (t : Tree) (s : ℝ) :
    HasDerivAt (fun r => exactAt r t) (treeForce (exactAt s) t) s := by
  apply ((hasDerivAt_pow (vertices t) s).div_const (factorial t : ℝ)).congr_deriv
  cases t with
  | node ts =>
    have hv : (vertices (.node ts) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [vertices]; omega)
    rw [factorial, Nat.cast_mul, mul_div_mul_left _ _ hv, vertices, Nat.add_sub_cancel_left,
      treeForce, exact_product]

private theorem exact_sum (ls : List (List Tree)) (s : ℝ) :
    HasDerivAt (fun r => (ls.map fun ts => exactAt r (.node ts)).sum)
      (ls.map fun ts => treeForce (exactAt s) (.node ts)).sum s := by
  induction ls with
  | nil => exact hasDerivAt_const s (0 : ℝ)
  | cons ts ls ih => exact (exact_ode (.node ts) s).add ih

private def Moves (z : ℝ → W) : Prop :=
  ∀ t s, HasDerivAt (fun r => z r t) (slope (z s) t) s

/-- The pruning identity for the exact weights. At a nontrivial tree, the
two formulas for the derivative agree at time zero. Their derivatives agree
by the induction hypothesis on the children and the product rule. -/
private theorem exact_moves : Moves exactAt := by
  intro t
  let rule (u : Tree) := ∀ s, HasDerivAt (fun r => exactAt r u) (slope (exactAt s) u) s
  apply Tree.rec (motive_1 := rule) (motive_2 := fun us => ∀ u ∈ us, rule u) _ _ _ t
  · intro ts ih s
    apply (exact_ode _ _).congr_deriv
    match ts with
    | [] => rfl
    | u :: us =>
      have eq := fixed_difference
        (f := fun r => childrenProduct (exactAt r) (u :: us))
        (g := fun r => rowSum (exactAt r) (u :: us))
        (v := fun r => rowSum (treeForce (exactAt r)) (u :: us))
        (fun r => force_deriv _ _ _ (fun v hv => ih v hv r))
        (fun r => exact_sum (prune (u :: us)) r) s
      have hz : exactAt 0 = fun _ => 0 := congrArg Prod.fst diag_zero
      have e : childrenProduct (exactAt s) (u :: us) - rowSum (exactAt s) (u :: us) = 0 := by
        rw [eq, hz]
        simp [childrenProduct, rowSum]
      exact sub_eq_zero.mp e
  · simp
  · intro u us hu hus v hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact hu
    · exact hus _ h

private theorem move_shear {z w : ℝ → W} (hz : Moves z) (hw : Moves w) (h : ℝ) :
    Moves (fun r t => z r t + h * treeForce (w r) t) := by
  rintro ⟨ts⟩ s
  have hd := force_deriv w ts s (fun u _ => hw u s)
  apply ((hz (.node ts) s).add (hd.const_mul h)).congr_deriv
  cases ts with
  | nil => simp [slope, rowSum, prune]
  | cons u us => simp only [slope, rowSum, List.sum_map_add, List.sum_map_mul_left]

private def PairMoves (q : ℝ → Pair) : Prop :=
  Moves (fun r => (q r).1) ∧ Moves (fun r => (q r).2)

private theorem move_strang {q : ℝ → Pair} (hq : PairMoves q) (h : ℝ) :
    PairMoves (fun r => strang h (q r)) := by
  have hu := move_shear hq.1 hq.2 (h/2)
  have hv := move_shear hq.2 hu h
  exact ⟨move_shear hu hv (h/2), hv⟩

private theorem move_walk (ds : List ℝ) (h : ℝ) (q : ℝ → Pair) (hq : PairMoves q) :
    PairMoves (fun r => walk ds h (q r)) := by
  induction ds generalizing q with
  | nil => exact hq
  | cons a ds ih => exact ih _ (move_strang hq (h*a))

/-- Under exactness through degree p, each defect through degree p+1 is
independent of the initial time, without a restriction on step lengths. -/
theorem shift_defect {ds : List ℝ} {p : ℕ} (he : Exact ds p) (s h : ℝ) (b : Bool)
    (t : Tree) (ht : vertices t ≤ p+1) :
    coord b (walk ds h (diag s)) t - exactAt (s+h) t =
      coord b (walk ds h (diag 0)) t - exactAt h t := by
  have hw : Moves (fun r => coord b (walk ds h (diag r))) := by
    have hm := move_walk ds h diag ⟨exact_moves, exact_moves⟩
    cases b
    · exact hm.2
    · exact hm.1
  have hd (r : ℝ) : HasDerivAt (fun a => coord b (walk ds h (diag a)) t)
      (slope (exactAt (r+h)) t) r := by
    apply (hw t r).congr_deriv
    exact slope_congr t (fun u hu => he r h b u (by omega))
  have hx (r : ℝ) : HasDerivAt (fun a => exactAt (a+h) t) (slope (exactAt (r+h)) t) r := by
    simpa only [Function.comp_def, mul_one] using
      (exact_moves t (r+h)).comp r ((hasDerivAt_id' r).add_const h)
  simpa only [zero_add] using fixed_difference hd hx s

#print axioms shift_defect

end
end Williamson.Composition
