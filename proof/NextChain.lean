import TripleJump
import Endpoints

/-!
The first omitted chain for the five-level symmetric composition.
We propagate just the thirteen chain coordinates in each of the two copies.
All interval endpoints have the common positive denominator 10^120.
-/
namespace Williamson.Composition
open Certificate.Enumeration
set_option maxHeartbeats 1500000

def chain : ℕ → Tree
  | 0 => .node []
  | k+1 => .node [chain k]

theorem chain_vertices (k : ℕ) : vertices (chain k) = k + 1 := by
  induction k with
  | zero => simp [chain, vertices]
  | succ k ih =>
    rw [chain, vertices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ih]
    omega

theorem chain_factorial (k : ℕ) : factorial (chain k) = (k+1).factorial := by
  induction k with
  | zero => simp [chain, factorial, vertices]
  | succ k ih =>
    rw [chain, factorial, ← chain, chain_vertices, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ih, Nat.factorial_succ (k+1)]

namespace ChainCheck
open Boxes
attribute [local irreducible] scale

private theorem zero_ok : Holds 0 0 := by
  change (↑(0 : ℤ) : ℝ) ≤ 0 * scale ∧ (0 : ℝ) * scale ≤ (0 : ℤ)
  simp

private theorem one_ok : Holds 1 1 := by
  change (scale : ℝ) ≤ 1 * scale ∧ (1 : ℝ) * scale ≤ (scale : ℝ)
  simp

private theorem half_ok : Holds (rat 1 2) ((1 : ℝ) / 2) := by
  simpa using holds_rat 1 2 (by decide)

/-- The integers below are candidates only. Certification checks both
consecutive endpoints by integer powers before using them. -/
private def lower : ℕ → ℤ
  | 0 => 1351207191959657634047687808971460826921999376217144828328705997689302643108689690122056223022455190888592545625425558070
  | 1 => 1174671758089363384495069436557145464100183370006944805023054991769312565450375345011743662815937006746169663530498602536
  | 2 => 1116182939325385791126847515080905563762329884474758127974468606748575799212466893587311308402269270132901743781469291317
  | 3 => 1087027106299170753948225715190358784474635969125314542985452464758057194825563011371883325437831015920433766807390778913
  | 4 => 1069565719632537946376533200696082428136292474249691666075173741703503927435924924730639456444612119305679320672904366700
  | _ => 0

private def outerI (k : ℕ) : I := ⟨lower k, lower k + 1⟩
private def innerI (k : ℕ) : I := 1 + -(outerI k + outerI k)

private def bracket (n : ℕ) (i : I) : Prop :=
  0 ≤ i.lo ∧ 0 ≤ 2 * i.hi - scale ∧
    (2 * i.lo - scale)^n < 2 * i.lo^n ∧ 2 * i.hi^n < (2 * i.hi - scale)^n

private instance (n : ℕ) (i : I) : Decidable (bracket n i) := by
  unfold bracket
  infer_instance

private theorem checked {k : ℕ} (hk : k < 5) :
    bracket (2*(k+1)+1) (outerI k) := by
  have h : (List.range 5).all (fun j =>
      decide (bracket (2*(j+1)+1) (outerI j))) = true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk))

/-- For the positive root r with r^n = 2, compare 2L-S with rL and rU with
2U-S. Here L,U are integer endpoints and S is the common denominator. -/
private theorem outer_ok {n : ℕ} (c : Scales n) {i : I} (h : bracket n i) :
    Holds i c.a := by
  obtain ⟨h0,h1,hl,hu⟩ := h
  have hL : (0 : ℝ) ≤ i.lo := by exact_mod_cast h0
  have hU : (0 : ℝ) ≤ 2 * (i.hi : ℝ) - scale := by exact_mod_cast h1
  have hr : 0 < c.root := lt_trans zero_lt_one c.range.1
  have hleft : 2 * (i.lo : ℝ) - scale < c.root * (i.lo : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ n (mul_nonneg hr.le hL) ?_
    rw [mul_pow, c.power]
    exact_mod_cast hl
  have hright : c.root * (i.hi : ℝ) < 2 * (i.hi : ℝ) - scale := by
    refine lt_of_pow_lt_pow_left₀ n hU ?_
    rw [mul_pow, c.power]
    exact_mod_cast hu
  rw [Holds, c.first, div_mul_eq_mul_div, one_mul,
    le_div_iff₀ (sub_pos.mpr c.range.2), div_le_iff₀ (sub_pos.mpr c.range.2)]
  constructor
  · linarith only [hleft]
  · linarith only [hright]

private theorem scales_ok {k : ℕ} (hk : k < 5) :
    Holds (outerI k) (scales k).a ∧ Holds (innerI k) (scales k).b := by
  have h := outer_ok (scales k) (checked hk)
  refine ⟨h, ?_⟩
  have he : (scales k).b = 1 + -((scales k).a + (scales k).a) := by
    linarith only [(scales k).sum]
  rw [he]
  exact holds_add one_ok (holds_neg (holds_add h h))

private abbrev V := Vector I 13
private abbrev Box := V × V

private def source (v : V) (i : Fin 13) : I :=
  if i.val = 0 then 1 else v[i.val-1]'(by omega)

private def update (h : I) (u v : V) : V :=
  Vector.ofFn fun i => u[i] + h * source v i

private def factorI (h : I) (z : Box) : Box :=
  let h2 := h * rat 1 2
  let a := update h2 z.1 z.2
  let b := update h z.2 a
  (update h2 a b, b)

/-- The recursion follows the outer, middle, outer order of walk_triple. -/
private def replay : ℕ → I → Box → Box
  | 0, h, z => factorI h z
  | k+1, h, z =>
    let a := h * outerI k
    let b := h * innerI k
    replay k a (replay k b (replay k a z))

private def initial : Box := (Vector.replicate 13 0, Vector.replicate 13 0)
private def errorI : I := (replay 5 1 initial).2[12] + -rat 1 6227020800

private def Encloses (v : V) (x : W) : Prop :=
  ∀ i : Fin 13, Holds v[i.val] (x (chain i.val))

private def Covers (z : Box) (q : Pair) : Prop :=
  Encloses z.1 q.1 ∧ Encloses z.2 q.2

private theorem source_ok {v : V} {x : W} (hv : Encloses v x) (i : Fin 13) :
    Holds (source v i) (treeForce x (chain i.val)) := by
  rcases i with ⟨k,hk⟩
  cases k with
  | zero => simpa [source, chain, treeForce, childrenProduct] using one_ok
  | succ k =>
    simpa [source, chain, treeForce, childrenProduct] using hv ⟨k, by omega⟩

private theorem update_ok {h : I} {t : ℝ} (ht : Holds h t) {u v : V} {x y : W}
    (hu : Encloses u x) (hv : Encloses v y) :
    Encloses (update h u v) (fun j => x j + t * treeForce y j) := by
  intro i
  rw [update, Vector.getElem_ofFn]
  exact holds_add (hu i) (holds_mul ht (source_ok hv i))

private theorem factor_ok {h : I} {t : ℝ} (ht : Holds h t)
    {z : Box} {q : Pair} (hz : Covers z q) : Covers (factorI h z) (strang t q) := by
  have hh : Holds (h * rat 1 2) (t / 2) := by
    simpa only [← mul_div_assoc, mul_one] using holds_mul ht half_ok
  have ha := update_ok hh hz.1 hz.2
  have hb := update_ok ht hz.2 ha
  exact ⟨update_ok hh ha hb, hb⟩

private theorem replay_ok {k : ℕ} (hk : k ≤ 5) {h : I} {t : ℝ} (ht : Holds h t)
    {z : Box} {q : Pair} (hz : Covers z q) :
    Covers (replay k h z) (walk (factors k) t q) := by
  induction k generalizing h t z q with
  | zero =>
    rw [factors, walk, List.foldl_cons, List.foldl_nil, mul_one, replay]
    exact factor_ok ht hz
  | succ k ih =>
    obtain ⟨ha,hb⟩ := scales_ok (show k < 5 from hk)
    have hka := holds_mul ht ha
    have hkb := holds_mul ht hb
    have hk' : k ≤ 5 := by omega
    rw [factors, walk_triple, replay]
    exact ih hk' hka (ih hk' hkb (ih hk' hka hz))

private theorem initial_ok : Covers initial (diag 0) := by
  rw [diag_zero]
  have hv : Encloses (Vector.replicate 13 0) (fun _ => 0) := by
    intro i
    rw [Vector.getElem_replicate]
    exact zero_ok
  exact ⟨hv,hv⟩

private theorem error_ok : Holds errorI
    ((walk (factors 5) 1 (diag 0)).2 (chain 12) - 1 / (factorial (chain 12) : ℝ)) := by
  have hw := replay_ok (k := 5) (by decide) one_ok initial_ok
  have hc : factorial (chain 12) = 6227020800 := by
    rw [chain_factorial]
    decide
  rw [hc, sub_eq_add_neg]
  have ht : Holds (rat 1 6227020800) ((1 : ℝ) / (6227020800 : ℕ)) := by
    simpa using holds_rat 1 6227020800 (by decide)
  exact holds_add (hw.2 ⟨12, by decide⟩) (holds_neg ht)

private theorem checked_error :
    9195 * scale < 100000 * errorI.lo ∧ 100000 * errorI.hi < 9196 * scale := by
  native_decide

theorem error_bounds :
    (9195 : ℝ) / 100000 <
      (walk (factors 5) 1 (diag 0)).2 (chain 12) - 1 / (factorial (chain 12) : ℝ) ∧
    (walk (factors 5) 1 (diag 0)).2 (chain 12) - 1 / (factorial (chain 12) : ℝ) <
      (9196 : ℝ) / 100000 := by
  have hl : 9195 * (scale : ℝ) < 100000 * (errorI.lo : ℝ) := by
    exact_mod_cast checked_error.1
  have hu : 100000 * (errorI.hi : ℝ) < 9196 * (scale : ℝ) := by
    exact_mod_cast checked_error.2
  constructor
  · apply lt_of_mul_lt_mul_right _ positive.le
    linarith only [hl, error_ok.1]
  · apply lt_of_mul_lt_mul_right _ positive.le
    linarith only [hu, error_ok.2]

end ChainCheck

theorem next_chain : (walk (factors 5) 1 (diag 0)).2 (chain 12) ≠
    1 / (factorial (chain 12) : ℝ) := by
  have hp : (0 : ℝ) < 9195 / 100000 := by norm_num
  exact (sub_pos.mp (hp.trans ChainCheck.error_bounds.1)).ne'

#print axioms chain_vertices
#print axioms chain_factorial
#print axioms ChainCheck.error_bounds
#print axioms next_chain
end Williamson.Composition
