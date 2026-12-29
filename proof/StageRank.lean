import RankProof
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Determinant

/-!
Sharp stage count for full row rank. The map below uses all 2s − 1
independent coefficients. The determinant certificate is used only for the
first admissible stage count. Padding by zero stages gives a regular point
for every larger count and a nonvanishing polynomial on coefficient space.
-/
namespace Williamson.Rank.Stage
open Certificate Metric Set
noncomputable section
set_option maxHeartbeats 1500000

variable {n r s d k : ℕ}

abbrev Params (s : ℕ) := Space (2*s-1)

/-- Column zero is the fixed A₁. Columns 1,2,3,… are B₁,A₂,B₂,…. -/
def col (x : Space d) (k : ℕ) : ℝ :=
  if h : 0 < k ∧ k-1 < d then x ⟨k-1,h.2⟩ else 0

def method (s : ℕ) (x : Params s) : Method s :=
  ⟨(List.range s).map (fun i => (col x (2*i), col x (2*i+1))), by
    refine ⟨by simp, ?_⟩
    cases s with
    | zero => rfl
    | succ t => simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, col]⟩

def encode (cs : Method s) : Params s := fun j =>
  let ab := cs.val[(j.val+1)/2]?.getD (0,0)
  if (j.val+1)%2 = 0 then ab.1 else ab.2

theorem method_encode (cs : Method s) : method s (encode cs) = cs := by
  apply Subtype.ext
  apply List.ext_getElem ((method s (encode cs)).property.1.trans cs.property.1.symm)
  intro i _ hi
  have his := hi.trans_eq cs.property.1
  simp only [method, List.getElem_map, List.getElem_range]
  apply Prod.ext
  · by_cases h : i = 0
    · subst i
      have h0 := cs.property.2
      rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem hi,
        Option.getD_some] at h0
      simpa [col] using h0.symm
    · have hc : 0 < 2*i ∧ 2*i-1 < 2*s-1 := by omega
      simp only [col, dif_pos hc, encode, show 2*i-1+1 = 2*i by omega,
        show 2*i%2 = 0 by omega, show 2*i/2 = i by omega, if_pos,
        List.getElem?_eq_getElem hi, Option.getD_some]
  · have hc : 0 < 2*i+1 ∧ 2*i+1-1 < 2*s-1 := by omega
    simp only [col, dif_pos hc, encode, show 2*i+1-1+1 = 2*i+1 by omega,
      show (2*i+1)%2 ≠ 0 by omega, show (2*i+1)/2 = i by omega, if_false,
      List.getElem?_eq_getElem hi, Option.getD_some]

theorem encode_method (s : ℕ) (x : Params s) : encode (method s x) = x := by
  funext j
  have hj : (j.val+1)/2 < s := by omega
  have hi := hj.trans_eq (method s x).property.1.symm
  simp only [encode, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [method, List.getElem_map, List.getElem_range]
  have hk : 0 < j.val+1 ∧ j.val+1-1 < 2*s-1 := by omega
  by_cases hp : (j.val+1)%2 = 0
  · rw [if_pos hp, show 2*((j.val+1)/2) = j.val+1 by omega, col, dif_pos hk]
    exact congrArg x (Fin.ext (show j.val+1-1 = j.val by omega))
  · rw [if_neg hp, show 2*((j.val+1)/2)+1 = j.val+1 by omega, col, dif_pos hk]
    exact congrArg x (Fin.ext (show j.val+1-1 = j.val by omega))

/-- No free coefficients are omitted and no redundant coordinates are used. -/
def parameterization (s : ℕ) : Params s ≃ Method s :=
  ⟨method s, encode, encode_method s, method_encode⟩

def retained (n r s : ℕ) (x : Params s) : Space r := fun j =>
  (run (force table) (method s x).val).z ((keep n).toArray[j.val]?.getD 0)

def pad (hs : (r+2)/2 ≤ s) (u : Space r) : Method s :=
  ⟨(family ((r+2)/2) u).val ++ List.replicate (s-(r+2)/2) (0,0), by
    refine ⟨?_, ?_⟩
    · rw [List.length_append, List.length_replicate, (family _ _).property.1]
      omega
    · have h := (family ((r+2)/2) u).property.2
      cases he : (family ((r+2)/2) u).val with
      | nil => have hh := (family ((r+2)/2) u).property.1; rw [he, List.length_nil] at hh; omega
      | cons _ _ => rw [he] at h; exact h⟩

def embedding (hs : (r+2)/2 ≤ s) (u : Space r) : Params s := encode (pad hs u)

theorem zero_tail (z : State ℕ ℝ) (m : ℕ) :
    ((List.replicate m ((0,0) : ℝ × ℝ)).foldl (stage (force table)) z).z = z.z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp [stage]

theorem padded_slice (n : ℕ) (hs : (r+2)/2 ≤ s) :
    retained n r s ∘ embedding hs = slice table (keep n).toArray (inputs ((r+2)/2)) := by
  funext u j
  simp only [Function.comp_apply, retained, embedding, method_encode, pad, run, List.foldl_append,
    zero_tail, family, slice]

theorem diff_embedding (hs : (r+2)/2 ≤ s) : Differentiable ℝ (embedding hs) := by
  have hd (i : ℕ) : Differentiable ℝ (fun u : Space r => ((pad hs u).val[i]?).getD (0,0)) := by
    simp only [pad, family, List.getElem?_append, List.length_map, List.getElem?_map]
    by_cases h : i < (inputs ((r+2)/2)).length
    · simp only [if_pos h, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some,
        realInput, coeff]
      exact ((differentiable_const _).add (lin _).differentiable).prodMk
        ((differentiable_const _).add (lin _).differentiable)
    · simp only [if_neg h]
      exact differentiable_const _
  apply differentiable_pi.mpr
  intro i
  simp only [embedding, encode]
  by_cases h : (i.val+1)%2 = 0
  · simp only [if_pos h]
    exact (hd _).fst
  · simp only [if_neg h]
    exact (hd _).snd

/-- Polynomial dependence of each coordinate and each directional derivative. -/
def Poly (f : Space d → ℝ) := ∃ p : MvPolynomial (Fin d) ℝ, ∀ x, MvPolynomial.eval x p = f x

structure Regular (f : Space d → ℝ) : Prop where
  diff : Differentiable ℝ f
  val : Poly f
  dir : ∀ v, Poly (fun x => fderiv ℝ f x v)

variable {f g : Space d → ℝ}

theorem Poly.const (c : ℝ) : Poly (fun _ : Space d => c) :=
  ⟨MvPolynomial.C c, fun _ => MvPolynomial.eval_C _⟩

theorem Poly.add (a : Poly f) (b : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p+q, fun x => by rw [map_add, hp, hq]⟩

theorem Poly.mul (a : Poly f) (b : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p*q, fun x => by rw [map_mul, hp, hq]⟩

theorem Regular.const (c : ℝ) : Regular (fun _ : Space d => c) := by
  refine ⟨differentiable_const _, Poly.const _, fun v => ?_⟩
  simpa using Poly.const (d := d) 0

theorem Regular.add (a : Regular f) (b : Regular g) : Regular (fun x => f x + g x) := by
  refine ⟨a.diff.add b.diff, a.val.add b.val, fun v => ?_⟩
  have h (x : Space d) := ((a.diff x).hasFDerivAt.fun_add (b.diff x).hasFDerivAt).fderiv
  simp only [h, ContinuousLinearMap.add_apply]
  exact (a.dir v).add (b.dir v)

theorem Regular.mul (a : Regular f) (b : Regular g) : Regular (fun x => f x * g x) := by
  refine ⟨a.diff.mul b.diff, a.val.mul b.val, fun v => ?_⟩
  have h (x : Space d) := ((a.diff x).hasFDerivAt.fun_mul (b.diff x).hasFDerivAt).fderiv
  simp only [h, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact (a.val.mul (b.dir v)).add (b.val.mul (a.dir v))

theorem regular_col (i : ℕ) : Regular (fun x : Space d => col x i) := by
  by_cases h : 0 < i ∧ i-1 < d
  · simp only [col, dif_pos h]
    let j : Fin d := ⟨i-1,h.2⟩
    refine ⟨fun x => (hasFDerivAt_apply j x).differentiableAt,
      ⟨MvPolynomial.X j, fun _ => MvPolynomial.eval_X _⟩, fun v => ?_⟩
    refine ⟨MvPolynomial.C (v j), fun x => ?_⟩
    rw [MvPolynomial.eval_C]
    exact (congrArg (fun D : Space d →L[ℝ] ℝ => D v) (hasFDerivAt_apply j x).fderiv).symm
  · simp only [col, dif_neg h]
    exact Regular.const _

theorem regular_mon (z : Space d → ℕ → ℝ) (l : List ℕ)
    (hz : ∀ j, Regular (fun x => z x j)) : Regular (fun x => mon (z x) l) := by
  induction l with
  | nil => simpa [mon] using Regular.const (d := d) 1
  | cons i l ih => simpa only [mon, List.map_cons, List.prod_cons] using (hz i).mul ih

def RegularState (a : Space d → State ℕ ℝ) :=
  ∀ j, Regular (fun x => (a x).z j) ∧ Regular (fun x => (a x).v j)

theorem regular_retained (n r s : ℕ) (j : Fin r) : Regular (fun x => retained n r s x j) := by
  let pair := fun (x : Params s) (i : ℕ) => (col x (2*i), col x (2*i+1))
  have go (l : List ℕ) (a : Params s → State ℕ ℝ) (ha : RegularState a) :
      RegularState (fun x => (l.map (pair x)).foldl (stage (force table)) (a x)) := by
    induction l generalizing a with
    | nil => exact ha
    | cons i l ih =>
      simp only [List.map_cons, List.foldl_cons]
      apply ih (fun x => stage (force table) (a x) (pair x i))
      intro t
      have hf := regular_mon (fun x => (a x).z) (kids table t) (fun k => (ha k).1)
      have hw := ((regular_col (2*i)).mul (ha t).2).add hf
      exact ⟨(ha t).1.add ((regular_col (2*i+1)).mul hw),hw⟩
  exact (go (List.range s) (fun _ => zero) (fun _ => ⟨Regular.const 0,Regular.const 0⟩)
    ((keep n).toArray[j.val]?.getD 0)).1

theorem diff_retained (n r s : ℕ) : Differentiable ℝ (retained n r s) :=
  differentiable_pi.mpr fun j => (regular_retained n r s j).diff

def Full (n r s : ℕ) (x : Params s) := Function.Surjective (fderiv ℝ (retained n r s) x)

theorem dimension {x : Params s} (hx : Full n r s x) : r ≤ 2*s-1 := by
  let D := (fderiv ℝ (retained n r s) x).toLinearMap
  have hr : LinearMap.range D = ⊤ := LinearMap.range_eq_top.mpr hx
  have h := D.finrank_range_add_finrank_ker
  rw [hr] at h
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at h
  omega

theorem slice_requires {u : Space k → Params s} {x : Space k} {L : Space k →L[ℝ] Space r}
    (hu : DifferentiableAt ℝ u x) (h : HasFDerivAt (retained n r s ∘ u) L x)
    (hs : Function.Surjective L) : r ≤ 2*s-1 := by
  have he := h.unique (((diff_retained n r s (u x)).hasFDerivAt).comp x hu.hasFDerivAt)
  refine dimension (n := n) (x := u x) ?_
  intro y
  obtain ⟨z,hz⟩ := hs y
  rw [he] at hz
  exact ⟨fderiv ℝ u x z,hz⟩


/-- The padded method is regular in the full space of coefficients. -/
theorem padded_full (h : (n,r) ∈ counts) (hs : (r+2)/2 ≤ s) :
    Full n r s (embedding hs 0) := by
  obtain ⟨L,hL⟩ := retained_derivative h
  have hh := ((diff_retained n r s (embedding hs 0)).hasFDerivAt).comp 0
    (diff_embedding hs 0).hasFDerivAt
  rw [padded_slice] at hh
  have he := hL.hasFDerivAt.unique hh
  intro y
  obtain ⟨z,hz⟩ := L.surjective y
  change (L : Space r →L[ℝ] Space r) z = y at hz
  rw [he] at hz
  exact ⟨fderiv ℝ (embedding hs) 0 z,hz⟩

/-- Minimality for full row rank does not imply minimality for solving
the order conditions, since a solution may be singular. -/
theorem sharp_stage_count (h : (n,r) ∈ counts) (s : ℕ) :
    (∃ x, Full n r s x) ↔ (r+2)/2 ≤ s := by
  constructor
  · rintro ⟨x,hx⟩
    have hr : r ≠ 0 := by intro he; subst r; simp [counts] at h
    have := dimension hx
    omega
  · intro hs
    exact ⟨_,padded_full h hs⟩

/-- At each full-rank point a fixed linear section detects full rank by
the nonvanishing of a polynomial determinant. -/
theorem principal_neighborhood {x : Params s} (hx : Full n r s x) :
    ∃ p : MvPolynomial (Fin (2*s-1)) ℝ, MvPolynomial.eval x p ≠ 0 ∧
      ∀ y, MvPolynomial.eval y p ≠ 0 → Full n r s y := by
  let D := fun y => (fderiv ℝ (retained n r s) y).toLinearMap
  obtain ⟨B,hB⟩ := (D x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hx)
  let A := fun y => (D y).comp B
  have hp (i j : Fin r) : Poly (fun y => LinearMap.toMatrix' (A y) i j) := by
    let v := B (fun k => if k = j then 1 else 0)
    have he : (fun y => LinearMap.toMatrix' (A y) i j) =
        fun y => fderiv ℝ (fun z => retained n r s z i) y v := by
      funext y
      rw [LinearMap.toMatrix'_apply,
        (hasFDerivAt_pi'.1 (diff_retained n r s y).hasFDerivAt i).fderiv]
      rfl
    rw [he]
    exact (regular_retained n r s i).dir v
  unfold Poly at hp
  choose q hq using hp
  let p := (Matrix.of q).det
  have he (y : Params s) : MvPolynomial.eval y p = LinearMap.det (A y) := by
    unfold p
    rw [RingHom.map_det, ← LinearMap.det_toMatrix']
    exact congrArg Matrix.det (Matrix.ext fun i j => hq i j y)
  refine ⟨p, ?_, ?_⟩
  · have ha : A x = LinearMap.id := hB
    rw [he, ha, LinearMap.det_id]
    exact one_ne_zero
  · intro y hy
    rw [he, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
      LinearMap.isUnit_iff_range_eq_top, LinearMap.range_eq_top] at hy
    intro z
    obtain ⟨u,hu⟩ := hy z
    exact ⟨B u, hu⟩

theorem open_full (n r s : ℕ) : IsOpen {x | Full n r s x} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨p,hp,hs⟩ := principal_neighborhood (show Full n r s x from hx)
  exact ⟨{y | MvPolynomial.eval y p ≠ 0}, fun y hy => hs y hy,
    isOpen_ne_fun (MvPolynomial.continuous_eval p) continuous_const,hp⟩

theorem dense_nonzero (p : MvPolynomial (Fin d) ℝ) (hp : p ≠ 0) :
    Dense {x | MvPolynomial.eval x p ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x,hx⟩
  obtain ⟨a,ha,hu⟩ := Metric.isOpen_iff.mp hU x hx
  by_contra hn
  apply hp
  apply MvPolynomial.funext_set (fun i => ball (x i) a)
  · intro i
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  · intro y hy
    have hb : y ∈ ball x a := by
      rw [mem_ball, dist_eq_norm]
      apply (pi_norm_lt_iff ha).mpr
      intro i
      simpa only [mem_ball,dist_eq_norm,Pi.sub_apply] using hy i (mem_univ i)
    rw [map_zero]
    by_contra he
    exact hn ⟨y,hu hb,he⟩

/-- A principal Zariski open containing the padded witness is dense in
the ordinary topology, and the derivative is surjective throughout it. -/
theorem generic_full (h : (n,r) ∈ counts) (hs : (r+2)/2 ≤ s) :
    ∃ p : MvPolynomial (Fin (2*s-1)) ℝ, p ≠ 0 ∧
      MvPolynomial.eval (embedding hs 0) p ≠ 0 ∧
      Dense {x | MvPolynomial.eval x p ≠ 0} ∧
      ∀ y, MvPolynomial.eval y p ≠ 0 → Full n r s y := by
  obtain ⟨p,hp,hq⟩ := principal_neighborhood (padded_full h hs)
  have hn : p ≠ 0 := by intro he; rw [he, map_zero] at hp; exact hp rfl
  exact ⟨p,hn,hp,dense_nonzero p hn,hq⟩

theorem dense_full (h : (n,r) ∈ counts) (hs : (r+2)/2 ≤ s) : Dense {x | Full n r s x} := by
  obtain ⟨_,_,_,hd,hs⟩ := generic_full h hs
  exact hd.mono fun y hy => hs y hy

theorem eleven (s : ℕ) : (∃ x, Full 3047 1808 s x) ↔ 905 ≤ s :=
  sharp_stage_count (n := 3047) (r := 1808) (by decide) s

#check sharp_stage_count
#check generic_full
#check eleven
#print axioms parameterization
#print axioms slice_requires
#print axioms padded_full
#print axioms sharp_stage_count
#print axioms principal_neighborhood
#print axioms open_full
#print axioms generic_full
#print axioms dense_full
#print axioms eleven

end
end Williamson.Rank.Stage
