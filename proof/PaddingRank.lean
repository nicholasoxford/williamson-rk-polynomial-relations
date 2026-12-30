import StageRank
import Tangent
import Yoshida

/-!
An obstruction to full rank at the *specific* padded witness.
All zero pairs appended to a prefix give just one extra first-order direction.
-/
namespace Williamson.Rank.Stage
open Certificate
noncomputable section
set_option maxHeartbeats 1800000

namespace Tail
variable {s k m n r : ℕ}

def entry (x : Params s) (i : ℕ) : ℝ × ℝ := (col x (2*i),col x (2*i+1))

def path (x v : Params s) (i : ℕ) : (ℝ → Certificate.Pair) × Certificate.Pair :=
  (fun t => entry (x + t • v) i, entry v i)

theorem col_path (x v : Params s) (j : ℕ) :
    HasDerivAt (fun t : ℝ => col (x + t • v) j) (col v j) 0 := by
  unfold col
  split
  · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (v ⟨j-1,by omega⟩)).const_add (x ⟨j-1,by omega⟩))
  · exact hasDerivAt_const _ _

theorem prefix_zero (x v : Params s) (l : List ℕ)
    (hv : ∀ i ∈ l, entry v i = (0,0)) (q : S) :
    ((l.map (path x v)).foldl (propagate table 0) (q,zero)).2 = zero := by
  have hd (z : ℕ → ℝ) (u : List ℕ) : dmon z (fun _ => 0) u = 0 := by
    induction u with
    | nil => rfl
    | cons j u ih => simp [dmon,ih]
  induction l generalizing q with
  | nil => rfl
  | cons i l ih =>
    have h : (propagate table 0) (q,zero) (path x v i) =
        (stage (force table) q (entry x i),zero) := by
      simp [path,propagate,tangent,zero,hv i (by simp),hd]
    rw [List.map_cons,List.foldl_cons,h]
    exact ih (fun j hj => hv j (List.mem_cons_of_mem _ hj)) _

theorem tail_sum (x v : Params s) (l : List ℕ)
    (hx : ∀ i ∈ l, entry x i = (0,0)) (q dq : S) (j : ℕ) :
    ((l.map (path x v)).foldl (propagate table 0) (q,dq)).2.z j =
      dq.z j + (l.map (fun i => (entry v i).2)).sum * force table q.z j := by
  induction l generalizing q dq with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.foldl_cons]
    generalize he : propagate table 0 (q,dq) (path x v i) = st
    obtain ⟨y,dy⟩ := st
    rw [ih (fun t ht => hx t (List.mem_cons_of_mem _ ht))]
    have e1 : y.z = q.z := by
      have h := congrArg (fun p : S × S => p.1.z) he
      simpa [propagate,path,hx i (by simp),stage] using h.symm
    have e2 : dy.z j = dq.z j + (entry v i).2 * force table q.z j := by
      have h := congrArg (fun p : S × S => p.2.z j) he
      simpa [propagate,path,hx i (by simp),stage,tangent] using h.symm
    rw [e1,e2,List.map_cons,List.sum_cons,add_mul,add_assoc]

def tail (k m : ℕ) := (List.range m).map (k+·)

def compress (k m : ℕ) : Params (k+m) →ₗ[ℝ] (Params k × ℝ) where
  toFun v := (fun j => col v (j.val+1), ((tail k m).map (fun i => (entry v i).2)).sum)
  map_add' x y := by
    have plus (j : ℕ) : col (x+y) j = col x j + col y j := by
      unfold col
      split <;> simp
    apply Prod.ext
    · funext j; exact plus _
    · simp only [entry,plus,List.sum_map_add,Prod.snd_add]
  map_smul' a x := by
    have scale (j : ℕ) : col (a • x) j = a * col x j := by
      unfold col
      split <;> simp
    apply Prod.ext
    · funext j; exact scale _
    · simp only [entry, scale, List.sum_map_mul_left, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]

theorem null_direction {x : Params (k+m)} (hx : ∀ i ∈ tail k m, entry x i = (0,0))
    {v : Params (k+m)} (hv : compress k m v = 0) :
    fderiv ℝ (retained n r (k+m)) x v = 0 := by
  have hv1 (j : ℕ) (ja : 0 < j) (jb : j < 2*k) : col v j = 0 := by
    have e := congrFun (congrArg Prod.fst hv) ⟨j-1,by omega⟩
    change col v (j-1+1) = 0 at e
    rwa [Nat.sub_add_cancel ja] at e
  have hpre (i : ℕ) (hi : i ∈ List.range k) : entry v i = (0,0) := by
    have hk := List.mem_range.mp hi
    refine Prod.ext ?_ (hv1 (2*i+1) (by omega) (by omega))
    by_cases h : i = 0
    · subst i
      simp [entry,col]
    · exact hv1 (2*i) (by omega) (by omega)
  have hsum : ((tail k m).map (fun i => (entry v i).2)).sum = 0 := congrArg Prod.snd hv
  let line (u : ℝ) := x + u • v
  have hl : HasDerivAt line v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have dl : HasDerivAt (retained n r (k+m) ∘ line)
      (fderiv ℝ (retained n r (k+m)) x v) 0 := by
    have H := ((diff_retained n r (k+m) (line 0)).hasFDerivAt).comp_hasDerivAt 0 hl
    rwa [show line 0 = x by simp [line]] at H
  let l := (List.range (k+m)).map (path x v)
  have hr := diff_run table 0 l (by
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact ⟨col_path x v (2*i),col_path x v (2*i+1)⟩)
  have hz (j : ℕ) : (l.foldl (propagate table 0) (zero,zero)).2.z j = 0 := by
    unfold l
    rw [List.range_add, List.map_append, List.foldl_append]
    let a := ((List.range k).map (path x v)).foldl (propagate table 0) (zero,zero)
    have he : a = (a.1, zero) := Prod.ext rfl (prefix_zero x v _ hpre zero)
    change (((tail k m).map (path x v)).foldl (propagate table 0) a).2.z j = 0
    rw [he,tail_sum x v _ hx,hsum,zero_mul,add_zero]
    rfl
  funext j
  let i := (keep n).toArray[j.val]?.getD 0
  have h := (hr i).1
  rw [hz] at h
  apply (hasDerivAt_pi.mp dl j).unique
  simpa only [Function.comp_apply,retained,method,line,l,List.map_map,entry,path,i]
    using h

theorem rank_bound {x : Params (k+m)} (hx : ∀ i ∈ tail k m, entry x i = (0,0)) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (retained n r (k+m)) x).toLinearMap)
      ≤ 2*k-1 + 1 := by
  let D := (fderiv ℝ (retained n r (k+m)) x).toLinearMap
  let C := compress k m
  have hker : LinearMap.ker C ≤ LinearMap.ker D := fun _ hv => null_direction hx hv
  have hdim := Submodule.finrank_mono hker
  have hsmall := (LinearMap.range C).finrank_le
  have hD := D.finrank_range_add_finrank_ker
  have hC := C.finrank_range_add_finrank_ker
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Module.finrank_self] at hsmall
  change Module.finrank ℝ (LinearMap.range D) ≤ 2*k-1 + 1
  omega

#print axioms rank_bound

/-- Each appended pair is zero at the evaluation point. -/
theorem entries {l : List (ℝ × ℝ)} (h : l.length = k)
    {cs : Method (k+m)} (he : cs.val = l ++ List.replicate m (0,0)) :
    ∀ i ∈ tail k m, entry (encode cs) i = (0,0) := by
  intro i hi
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
  have hub := List.mem_range.mp hu
  have hi' : k+u < k+m := by omega
  have hi'' : k+u < (method (k+m) (encode cs)).val.length := by
    rw [method_encode,cs.property.1]
    exact hi'
  have e : (method (k+m) (encode cs)).val[k+u]? = some (0,0) := by
    rw [method_encode,he,List.getElem?_append_right (by omega),h,
      Nat.add_sub_cancel_left, List.getElem?_replicate, if_pos hub]
  rw [List.getElem?_eq_getElem hi''] at e
  simp only [method,List.getElem_map,List.getElem_range,Option.some.injEq] at e
  exact e

def paddedWitness : Method (486 + 419) :=
  ⟨Composition.padded 5 419, Composition.target_905.1,
   by rw [List.headD_eq_head?_getD]; exact Composition.target_905.2.1⟩

def x905 : Params 905 := encode paddedWitness

theorem rank_905 :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (retained 3047 1808 905) x905).toLinearMap)
      ≤ 972 :=
  rank_bound (n := 3047) (r := 1808) (k := 486) (m := 419)
    (entries Composition.order_twelve.1 (cs := paddedWitness) rfl)

theorem singular_905 : ¬ Full 3047 1808 905 x905 := by
  intro h
  have hr : LinearMap.range (fderiv ℝ (retained 3047 1808 905) x905).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr h
  have hd := rank_905
  rw [hr] at hd
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at hd
  omega

theorem singular_solution :
    (∀ j ∈ keep 3047, (run (force table) (method 905 x905).val).z j = exactR j) ∧
      ¬ Full 3047 1808 905 x905 := by
  refine ⟨?_,singular_905⟩
  have h : method 905 x905 = paddedWitness := method_encode _
  rw [h, show paddedWitness.val = Composition.padded 5 419 from rfl]
  exact Composition.retained_905

#print axioms rank_905
#print axioms singular_905
#print axioms singular_solution
end Tail
end
end Williamson.Rank.Stage
