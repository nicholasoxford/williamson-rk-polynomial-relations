import BoxBounds
import Mathlib.Analysis.Calculus.Implicit
import MatrixRoot
import Mathlib.Tactic.NormNum

/-!
Index interpretation for the verified method tables.
The coefficient list is ordered as B₁,…,Bₛ,A₂,…,Aₛ.
-/

namespace Boxes.Validated
noncomputable section
set_option maxHeartbeats 500000
attribute [local irreducible] scale

variable {m : Method}

/-- Stage count, target order, active count and complementary dimension. -/
theorem table_data :
    tables.map (fun m => (steps m, m.order, dim m, 2 * steps m - 1 - dim m)) =
      [(9,5,17,0), (10,5,17,2), (18,6,35,0), (19,6,35,2), (20,6,35,4)] := by
  native_decide

theorem active_ok (hm : m ∈ tables) (i : Fin (dim m)) :
    direction m m.active[i] = some i ∧ m.active[i] < m.xs.size :=
  (checks hm).2.2.2.1 i

theorem coeff_active (hm : m ∈ tables) (v : Space (dim m)) (i : Fin (dim m)) :
    coeff m m.active[i] v = (center m m.active[i] : ℝ) / scale + v i := by
  simp only [coeff, (active_ok hm i).1]

theorem coeff_inactive (v : Space (dim m)) {k : ℕ} (hk : k ∉ m.active) :
    coeff m k v = (center m k : ℝ) / scale := by
  have h : direction m k = none := by
    apply List.find?_eq_none.mpr
    intro i _ hi
    exact hk (Array.mem_iff_getElem.mpr ⟨i.val, i.isLt, beq_iff_eq.mp hi⟩)
  simp only [coeff, h]

theorem stages_length (m : Method) (v : Space (dim m)) :
    (stages m v).length = steps m := by simp [stages]

theorem stages_get (m : Method) (v : Space (dim m)) {i : ℕ} (hi : i < steps m) :
    (stages m v)[i]'(hi.trans_eq (stages_length m v).symm) =
      (if i = 0 then 0 else coeff m (steps m + i - 1) v, coeff m i v) := by
  simp only [stages, List.getElem_map, List.getElem_range, pair]

theorem stages_injective (hm : m ∈ tables) : Function.Injective (stages m) := by
  intro u v huv
  have hp (i : ℕ) (hi : i < steps m) : pair m u i = pair m v i := by
    have eq : (stages m u)[i]? = (stages m v)[i]? := congrArg (fun cs => cs[i]?) huv
    rw [List.getElem?_eq_getElem (hi.trans_eq (stages_length m u).symm),
        List.getElem?_eq_getElem (hi.trans_eq (stages_length m v).symm),
        Option.some.injEq, stages_get m u hi, stages_get m v hi] at eq
    exact eq
  have hc (k : ℕ) (hk : k < m.xs.size) : coeff m k u = coeff m k v := by
    by_cases hs : k < steps m
    · exact congrArg Prod.snd (hp k hs)
    · have hx := (checks hm).1
      have hi : k + 1 - steps m < steps m := by omega
      have hn : k + 1 - steps m ≠ 0 := by omega
      have he : steps m + (k + 1 - steps m) - 1 = k := by omega
      simpa only [pair, if_neg hn, he] using congrArg Prod.fst (hp _ hi)
  funext i
  have e := hc m.active[i] (active_ok hm i).2
  rw [coeff_active hm, coeff_active hm] at e
  exact add_left_cancel e

#print axioms table_data
#print axioms coeff_active
#print axioms coeff_inactive
#print axioms stages_injective

end
end Boxes.Validated

/-!
A local chart for the full order-condition locus. Using all coefficients
as independent real variables distinguishes the dimension statement
from uniqueness on the affine slice with the inactive variables fixed.
-/

namespace Boxes.Validated
open Williamson Williamson.Certificate
noncomputable section
set_option maxHeartbeats 1000000

variable {m : Method} {n : ℕ}
abbrev Total (m : Method) := Space m.xs.size

def atCoeff (x : Space n) (k : ℕ) : ℝ := if h : k < n then x ⟨k,h⟩ else 0

def ambientPair (m : Method) (x : Total m) (i : ℕ) : ℝ × ℝ :=
  (if i = 0 then 0 else atCoeff x (steps m + i - 1), atCoeff x i)

def ambientStages (m : Method) (x : Total m) :=
  (List.range (steps m)).map (ambientPair m x)

def ambient (m : Method) (x : Total m) : Space (dim m) := fun i =>
  (run (force table) (ambientStages m x)).z (row m i) + -exactR (row m i)

def embed (m : Method) (v : Space (dim m)) : Total m := fun k => coeff m k.val v

theorem ambientStages_embed (hm : m ∈ tables) (v : Space (dim m)) :
    ambientStages m (embed m v) = stages m v := by
  unfold ambientStages stages
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  have hsize := (checks hm).1
  have hb : i < m.xs.size := by omega
  by_cases h0 : i = 0
  · simp only [ambientPair, pair, if_pos h0, atCoeff, dif_pos hb, embed]
  · have ha : steps m + i - 1 < m.xs.size := by omega
    simp only [ambientPair, pair, if_neg h0, atCoeff, dif_pos ha, dif_pos hb, embed]

theorem ambient_comp_embed (hm : m ∈ tables) : ambient m ∘ embed m = G m := by
  funext v i
  simp only [Function.comp_apply, ambient, ambientStages_embed hm, G, error, state]

theorem ambient_iff (hm : m ∈ tables) (x : Total m) :
    ambient m x = 0 ↔ ∀ j < ntrees m,
      (run (force table) (ambientStages m x)).z j = exactR j := by
  obtain ⟨_,_,hc,_⟩ := checks hm
  obtain ⟨hl,_,he⟩ := order_reduction hc (ambientStages m x)
  rw [← he]
  have hs : (keep (ntrees m)).toArray.size = dim m := by rw [List.size_toArray, hl]
  constructor
  · intro h j hj
    obtain ⟨i, hi, hij⟩ := Array.mem_iff_getElem.mp
      (show j ∈ (keep (ntrees m)).toArray by simpa using hj)
    have heq := congrFun h ⟨i, hi.trans_eq hs⟩
    simp only [ambient, row, Array.getElem?_eq_getElem hi, Option.getD_some, hij,
      Pi.zero_apply, ← sub_eq_add_neg, sub_eq_zero] at heq
    exact heq
  · intro h
    funext i
    have hi : i.val < (keep (ntrees m)).toArray.size := i.isLt.trans_eq hs.symm
    have hj : row m i ∈ keep (ntrees m) := by
      rw [row, Array.getElem?_eq_getElem hi, Option.getD_some]
      exact List.mem_toArray.mp (Array.getElem_mem hi)
    simp only [ambient, h _ hj, add_neg_cancel, Pi.zero_apply]

def Strict (x : Space n) (f : Space n → ℝ) := ∃ D : Space n →L[ℝ] ℝ, HasStrictFDerivAt f D x

variable {x : Space n} {f g : Space n → ℝ}

theorem Strict.add (a : Strict x f) (b : Strict x g) : Strict x (fun y => f y + g y) := by
  obtain ⟨_, hf⟩ := a
  obtain ⟨_, hg⟩ := b
  exact ⟨_, hf.fun_add hg⟩

theorem Strict.mul (a : Strict x f) (b : Strict x g) : Strict x (fun y => f y * g y) := by
  obtain ⟨_, hf⟩ := a
  obtain ⟨_, hg⟩ := b
  exact ⟨_, hf.fun_mul hg⟩

theorem strict_const (a : ℝ) : Strict x (fun _ => a) :=
  ⟨_, hasStrictFDerivAt_const _ _⟩

theorem strict_atCoeff (k : ℕ) : Strict x (fun y => atCoeff y k) := by
  by_cases hk : k < n
  · simp only [atCoeff, dif_pos hk]
    exact ⟨_, hasStrictFDerivAt_apply (𝕜 := ℝ) ⟨k,hk⟩ x⟩
  · simp only [atCoeff, dif_neg hk]
    exact strict_const _

theorem strict_mon (z : Space n → ℕ → ℝ) (l : List ℕ)
    (hz : ∀ i, Strict x (fun y => z y i)) : Strict x (fun y => mon (z y) l) := by
  induction l with
  | nil => simpa [mon] using strict_const (x := x) 1
  | cons j l ih => simpa only [mon, List.map_cons, List.prod_cons] using (hz j).mul ih

def StrictState (x : Space n) (s : Space n → State ℕ ℝ) :=
  ∀ j, Strict x (fun y => (s y).z j) ∧ Strict x (fun y => (s y).v j)

theorem strict_state (m : Method) (x : Total m) :
    StrictState x (fun y => run (force table) (ambientStages m y)) := by
  have go (l : List ℕ) (t : Total m → State ℕ ℝ) (ht : StrictState x t) :
      StrictState x (fun y => (l.map (ambientPair m y)).foldl (stage (force table)) (t y)) := by
    induction l generalizing t with
    | nil => exact ht
    | cons i l ih =>
      simp only [List.map_cons, List.foldl_cons]
      apply ih (fun y => stage (force table) (t y) (ambientPair m y i))
      intro j
      have hf := strict_mon (x := x) (fun y => (t y).z) (kids table j) (fun k => (ht k).1)
      have ha : Strict x (fun y => (ambientPair m y i).1) := by
        by_cases h : i = 0
        · simp only [ambientPair, if_pos h]
          exact strict_const _
        · simp only [ambientPair, if_neg h]
          exact strict_atCoeff _
      have hw := (ha.mul (ht j).2).add hf
      exact ⟨(ht j).1.add ((strict_atCoeff i).mul hw), hw⟩
  exact go (List.range (steps m)) (fun _ => zero) (fun _ => ⟨strict_const 0, strict_const 0⟩)

theorem strict_ambient (m : Method) (x : Total m) : ∃ L : Total m →L[ℝ] Space (dim m), HasStrictFDerivAt (ambient m) L x := by
  have hh (i : Fin (dim m)) : Strict x (fun y => ambient m y i) :=
    ((strict_state m x (row m i)).1).add (strict_const _)
  unfold Strict at hh
  choose a ha using hh
  exact ⟨ContinuousLinearMap.pi a, hasStrictFDerivAt_pi'.2 ha⟩

theorem embed_differentiable (m : Method) (v : Space (dim m)) :
    DifferentiableAt ℝ (embed m) v := by
  apply differentiableAt_pi.mpr
  intro i
  simp only [embed, coeff]
  cases direction m i.val with
  | none => exact differentiableAt_const _
  | some j => exact (differentiableAt_const _).add (hasFDerivAt_apply j v).differentiableAt

theorem ambient_surjective (hm : m ∈ tables) {v : Space (dim m)}
    {A : Space (dim m) →L[ℝ] Space (dim m)}
    (ha : HasFDerivAt (G m) A v) (hs : Function.Surjective A) :
    ∃ L : Total m →L[ℝ] Space (dim m), HasStrictFDerivAt (ambient m) L (embed m v) ∧ LinearMap.range L = ⊤ := by
  obtain ⟨L,hL⟩ := strict_ambient m (embed m v)
  have he := hL.hasFDerivAt.comp v (embed_differentiable m v).hasFDerivAt
  rw [ambient_comp_embed hm] at he
  have H := ha.unique he
  refine ⟨L,hL,LinearMap.range_eq_top.mpr ?_⟩
  intro y
  obtain ⟨z,hz⟩ := hs y
  rw [H] at hz
  exact ⟨(fderiv ℝ (embed m) v) z,hz⟩

/-- The zero set admits a chart in which the first coordinates are exactly
the reduced residuals. The complementary real vector space has the claimed
dimension. A nonsingular derivative on the active slice suffices. -/
theorem local_chart (hm : m ∈ tables) {v : Space (dim m)}
    (h0 : G m v = 0) {A : Space (dim m) →L[ℝ] Space (dim m)}
    (ha : HasFDerivAt (G m) A v) (hs : Function.Surjective A) :
    ∃ (K : Submodule ℝ (Total m))
      (e : OpenPartialHomeomorph (Total m) (Space (dim m) × K)),
      embed m v ∈ e.source ∧ e (embed m v) = (0,0) ∧
      (∀ x, (e x).1 = ambient m x) ∧ Module.finrank ℝ K = 2 * steps m - 1 - dim m := by
  obtain ⟨L,hL,hR⟩ := ambient_surjective hm ha hs
  refine ⟨LinearMap.ker L, hL.implicitToOpenPartialHomeomorph _ _ hR,
    hL.mem_implicitToOpenPartialHomeomorph_source hR, ?_, fun _ => rfl, ?_⟩
  · have he : ambient m (embed m v) = 0 := by
      rw [← Function.comp_apply (f := ambient m) (g := embed m), ambient_comp_embed hm, h0]
    rw [hL.implicitToOpenPartialHomeomorph_self hR, he]
  · have h := L.toLinearMap.finrank_range_add_finrank_ker
    have hr : LinearMap.range L.toLinearMap = ⊤ := hR
    rw [hr] at h
    simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at h
    change Module.finrank ℝ (LinearMap.ker L.toLinearMap) = _
    calc
      _ = dim m + Module.finrank ℝ (LinearMap.ker L.toLinearMap) - dim m :=
        (Nat.add_sub_cancel_left _ _).symm
      _ = 2 * steps m - 1 - dim m := congrArg (fun u => u - dim m) (h.trans (checks hm).1)

#print axioms ambient_iff
#print axioms strict_ambient
#print axioms ambient_surjective
#print axioms local_chart
end
end Boxes.Validated

namespace Boxes.Validated
open Williamson Metric
noncomputable section
set_option maxHeartbeats 1200000
variable {m : Method}

/-- Each table has a unique zero in the active slice. The derivative is
invertible throughout this closed box. -/
theorem verified_root (hm : m ∈ tables) :
    (∃! v, v ∈ closedBall (0 : Space (dim m)) ((10 : ℝ)^78 / 10^120) ∧ G m v = 0) ∧
    ∀ v ∈ closedBall (0 : Space (dim m)) ((10 : ℝ)^78 / 10^120), ∃ L : Space (dim m) ≃L[ℝ] Space (dim m),
      HasFDerivAt (G m) (L : Space (dim m) →L[ℝ] Space (dim m)) v := by
  exact MatrixRoot.validated (C := C m) (G := G m) (r := (10 : ℝ)^78 / 10^120)
    (e := (10 : ℝ)^36 / 10^120) (k := (10 : ℝ)^93 / 10^120)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (residual_bound hm) (jacobian_bound hm)

/-- A local chart at the certified root identifies the locus of all
order conditions with the vanishing of its first coordinates. -/
theorem verified_chart (hm : m ∈ tables) :
    ∃ (v : Space (dim m)) (K : Submodule ℝ (Total m))
      (e : OpenPartialHomeomorph (Total m) (Space (dim m) × K)),
      v ∈ closedBall (0 : Space (dim m)) ((10 : ℝ)^78 / 10^120) ∧
      embed m v ∈ e.source ∧ e (embed m v) = (0,0) ∧
      (∀ x, (e x).1 = 0 ↔ ∀ j < ntrees m,
        (run (Certificate.force Certificate.table) (ambientStages m x)).z j = Certificate.exactR j) ∧
      Module.finrank ℝ K = 2 * steps m - 1 - dim m := by
  obtain ⟨⟨v, ⟨hv,hg⟩, _⟩,ht⟩ := verified_root hm
  obtain ⟨L,hL⟩ := ht v hv
  obtain ⟨K, e, he, hp, hG, hd⟩ := local_chart hm hg hL L.surjective
  refine ⟨v,K,e,hv,he,hp,fun x => ?_,hd⟩
  rw [hG x,ambient_iff hm]

#print axioms verified_root
#print axioms verified_chart
end
end Boxes.Validated
