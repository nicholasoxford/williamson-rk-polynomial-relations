import TableStep
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
Necessity of the rooted-tree targets for classical local order. We use small-o
as positive h tends to zero. One finite polynomial test problem is enough.
On this problem alone, local order is equivalent to exactness for all h.
The implication from the tree targets to order on arbitrary smooth fields
is a separate question.
-/
namespace Williamson.Certificate.Necessity
open Enumeration Filter Topology Asymptotics
noncomputable section
set_option maxHeartbeats 1200000

variable {p n r : ℕ} {cs : List (ℝ × ℝ)} {k : WithTop ℕ∞}

/-- A coefficient of degree at most p must vanish if its monomial is o(h^p). -/
theorem coefficient_zero {d : ℕ} {c : ℝ} (hd : d ≤ p)
    (ho : (fun h : ℝ => h ^ d * c) =o[𝓝[>] 0] (fun h => h ^ p)) : c = 0 := by
  by_contra hc
  have hpos := abs_pos.mpr hc
  have hi : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Set.Ioo 0 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨h, h0, h1⟩ := (hi.and (ho.bound (half_pos hpos))).exists
  change ‖h ^ d * c‖ ≤ |c| / 2 * ‖h ^ p‖ at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos h0.1 d),
    abs_of_pos (pow_pos h0.1 p)] at h1
  have e := h1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h0.1.le h0.2.le hd) (half_pos hpos).le)
  rw [mul_comm (|c| / 2)] at e
  exact (half_lt_self hpos).not_ge (le_of_mul_le_mul_left e (pow_pos h0.1 d))

/-- Coordinatewise consistency on the triangular table problem, from zero. -/
def TestOrder (p n : ℕ) (cs : List (ℝ × ℝ)) : Prop :=
  ∀ i : Fin n, (fun h => advance cs (field n) 0 h i - path n h i)
    =o[𝓝[>] 0] (fun h => h ^ p)

theorem test_target (hn : n ≤ 3047) (ho : TestOrder p n cs)
    (i : Fin n) (hw : wt i.val ≤ p) :
    (run (force table) cs).z i.val = exactR i.val :=
  sub_eq_zero.mp (coefficient_zero hw
    ((ho i).congr_left fun h => error hn cs h i))

theorem test_iff_full (hc : (p,n,r) ∈ cuts) (cs : List (ℝ × ℝ)) :
    TestOrder p n cs ↔ (∀ j < n, (run (force table) cs).z j = exactR j) := by
  obtain ⟨_,hn,_,hb⟩ := bound hc
  constructor
  · intro ho j hj
    exact test_target hn ho ⟨j,hj⟩ ((hb j (hj.trans_le hn)).mp hj)
  · intro he i
    have hp := (all_steps_iff hn cs).mpr he
    simpa only [hp, sub_self] using
      (isLittleO_zero (E' := ℝ) (fun h : ℝ => h ^ p) (𝓝[>] 0))

theorem test_iff_exact (hc : (p,n,r) ∈ cuts) (cs : List (ℝ × ℝ)) :
    TestOrder p n cs ↔ (∀ h : ℝ, advance cs (field n) 0 h = path n h) :=
  (test_iff_full hc cs).trans (all_steps_iff (bound hc).2.1 cs).symm

theorem test_iff_retained (hc : (p,n,r) ∈ cuts) (cs : List (ℝ × ℝ)) :
    TestOrder p n cs ↔ (∀ j ∈ keep n, (run (force table) cs).z j = exactR j) :=
  (test_iff_full hc cs).trans (order_reduction (bound hc).2.2.1 cs).2.2.symm

theorem test_iff_trees (hc : (p,n,r) ∈ cuts) (cs : List (ℝ × ℝ)) :
    TestOrder p n cs ↔ (∀ t : Tree, vertices t ≤ p →
      (run treeForce cs).z t = 1 / (factorial t : ℝ)) :=
  (test_iff_retained hc cs).trans (tree_reduction hc cs).2.2

/-- Appending higher-degree coordinates does not change the test. -/
theorem wider_test {m : ℕ} (hc : (p,n,r) ∈ cuts) (hl : n ≤ m) (hu : m ≤ 3047)
    (cs : List (ℝ × ℝ)) : TestOrder p m cs ↔ TestOrder p n cs := by
  rw [test_iff_full hc cs]
  obtain ⟨_,hn,_,hb⟩ := bound hc
  constructor
  · intro ho j hj
    exact test_target hu ho ⟨j,hj.trans_le hl⟩ ((hb j (hj.trans_le hn)).mp hj)
  · intro he i
    by_cases h : i.val < n
    · refine (isLittleO_zero (E' := ℝ) (fun t : ℝ => t ^ p) (𝓝[>] 0)).congr_left ?_
      intro t
      rw [error hu, he _ h, sub_self, mul_zero]
    · have hw : p < wt i.val := lt_of_not_ge (fun e => h
        ((hb _ (i.isLt.trans_le hu)).mpr e))
      have ho := ((isLittleO_pow_pow (𝕜 := ℝ) hw).mono
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul_left
        ((run (force table) cs).z i.val - exactR i.val)
      exact ho.congr_left fun t => by rw [error hu, mul_comm]

/-- Universal norm estimate for one step, at arbitrary initial data. A curve
only has to solve the autonomous ODE in some neighborhood of time zero.
The parameter k allows any fixed regularity class, including smooth fields. -/
def LocalOrder (k : WithTop ℕ∞) (p : ℕ) (cs : List (ℝ × ℝ)) : Prop :=
  ∀ (n : ℕ) (F : (Fin n → ℝ) → Fin n → ℝ) (y : ℝ → Fin n → ℝ),
    ContDiff ℝ k F → (∀ᶠ t in 𝓝 0, HasDerivAt y (F (y t)) t) →
    (fun h => advance cs F (y 0) h - y h) =o[𝓝[>] 0] (fun h => h ^ p)

/-- The usual one-step bound O(h^(p+1)) implies the small-o hypothesis. -/
theorem of_bigO
    (ho : ∀ (n : ℕ) (F : (Fin n → ℝ) → Fin n → ℝ) (y : ℝ → Fin n → ℝ),
      ContDiff ℝ k F → (∀ᶠ t in 𝓝 0, HasDerivAt y (F (y t)) t) →
      (fun h => advance cs F (y 0) h - y h) =O[𝓝[>] 0] (fun h => h ^ (p+1))) :
    LocalOrder k p cs := by
  intro n F y hF hy
  exact (ho n F y hF hy).trans_isLittleO
    ((isLittleO_pow_pow (Nat.lt_succ_self p)).mono nhdsWithin_le_nhds)

theorem test_of_local (ho : LocalOrder k p cs) (hn : n ≤ 3047) : TestOrder p n cs := by
  have h := ho n (field n) (path n) (field_smooth n)
    (Eventually.of_forall (path_deriv hn))
  rw [path_zero hn] at h
  intro i
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [h.bound hc] with t ht
  exact (norm_le_pi_norm (advance cs (field n) 0 t - path n t) i).trans ht

/-- All retained conditions are necessary at each of the eleven cuts. -/
theorem necessary_retained (hc : (p,n,r) ∈ cuts) (ho : LocalOrder k p cs) :
    ∀ j ∈ keep n, (run (force table) cs).z j = exactR j :=
  (test_iff_retained hc cs).mp (test_of_local ho (bound hc).2.1)

/-- Every rooted tree through order eleven has the required coefficient.
Even a hypothetical method of higher order must pass these tests. -/
theorem necessary (ho : LocalOrder k p cs) (t : Tree) (ht : vertices t ≤ p)
    (ht' : vertices t ≤ 11) : (run treeForce cs).z t = 1 / (factorial t : ℝ) := by
  obtain ⟨hi,hw,_⟩ := complete t ht'
  exact (target cs ht').mpr
    (test_target le_rfl (test_of_local ho le_rfl) ⟨code t,hi⟩ (hw.le.trans ht))

theorem necessary_trees (hp : p ≤ 11) (ho : LocalOrder k p cs) :
    ∀ t : Tree, vertices t ≤ p → (run treeForce cs).z t = 1 / (factorial t : ℝ) :=
  fun t ht => necessary ho t ht (ht.trans hp)

#print axioms coefficient_zero
#print axioms of_bigO
#print axioms test_iff_trees
#print axioms necessary_trees
end
end Williamson.Certificate.Necessity
