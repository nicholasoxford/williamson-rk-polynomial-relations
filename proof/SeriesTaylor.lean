import Directions
import SmoothTaylor

/-!
Substitution of the finite series into a vector field. Each multilinear
term expands over ordered tuples of children. Grouping by parent automatically
includes all multiplicities, without a separate symmetry-factor convention.
-/
namespace Williamson.Certificate.Sufficiency
open Enumeration Necessity Filter Topology Asymptotics
noncomputable section
set_option maxHeartbeats 2000000

variable {p n r m d : ℕ}

def term (M : TaylorMaps d) (D : Directions n d) (z : ℕ → ℝ)
    (a : Fin m → Fin n) (h : ℝ) : Vec d :=
  (h ^ degree a * ∏ k, z (a k).val) • M m (fun k => D (a k))

theorem expand (M : TaylorMaps d) (D : Directions n d) (z : ℕ → ℝ) (m : ℕ) (h : ℝ) :
    h • M m (fun _ => series D z h) =
      ∑ a : Fin m → Fin n, term M D z a h := by
  unfold series
  rw [(M m).map_sum (α := fun _ => Fin n)
    (fun _ i => (h ^ wt i.val * z i.val) • D i), Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(M m).map_smul_univ (fun k => h ^ wt (a k).val * z (a k).val)
    (fun k => D (a k)), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    smul_smul, term, degree, pow_add, pow_one, mul_assoc]

theorem collect_term (hc : (p,n,r) ∈ cuts) (M : TaylorMaps d) (D : Directions n d)
    (z : ℕ → ℝ) (a : Fin m → Fin n) (h : ℝ) :
    (∑ i : Fin n, (h ^ wt i.val * force table z i.val) •
      (if degree a ≤ p ∧ parent a = i.val then M m (fun k => D (a k)) else 0)) =
    if degree a ≤ p then term M D z a h else 0 := by
  by_cases ha : degree a ≤ p
  · obtain ⟨hi,hw,_,he⟩ := parent_data hc a ha
    let j : Fin n := ⟨parent a,hi⟩
    rw [Finset.sum_eq_single j]
    · simp only [j,ha,hw,he,term,and_self,ite_true]
    · intro i _ hij
      have hne : parent a ≠ i.val := fun e => hij (Fin.ext e.symm)
      rw [if_neg (fun hh => hne hh.2),smul_zero]
    · simp
  · simp [ha]

theorem collect (hc : (p,n,r) ∈ cuts) (M : TaylorMaps d) (D : Directions n d)
    (hD : ∀ i, D i = assemble p M D i) (z : ℕ → ℝ) (h : ℝ) :
    series D (force table z) h =
      ∑ m ∈ Finset.range (p+1), ∑ a : Fin m → Fin n,
        if degree a ≤ p then term M D z a h else 0 := by
  unfold series
  conv_lhs =>
    arg 2
    ext i
    rw [hD i, assemble, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => collect_term hc M D z a h

theorem high_terms (hc : (p,n,r) ∈ cuts) (M : TaylorMaps d) (D : Directions n d)
    (hD : ∀ i, D i = assemble p M D i) (z : ℕ → ℝ) :
    (fun h : ℝ => h • (∑ m ∈ Finset.range (p+1), M m (fun _ => series D z h)) -
      series D (force table z) h) =O[𝓝 0] (fun h => h ^ (p+1)) := by
  have ht (m : ℕ) (a : Fin m → Fin n) :
      (fun h => term M D z a h -
        (if degree a ≤ p then term M D z a h else 0)) =O[𝓝 0] (fun h => h ^ (p+1)) := by
    by_cases ha : degree a ≤ p
    · simp only [if_pos ha, sub_self]
      exact isBigO_zero _ _
    · simp only [if_neg ha, sub_zero]
      exact term_bound (Nat.lt_of_not_ge ha) _ _
  have e := IsBigO.sum (s := Finset.range (p+1))
    (fun m _ => IsBigO.sum (s := Finset.univ) (fun a _ => ht m a))
  refine e.congr_left fun h => ?_
  simp only [Finset.smul_sum, expand, collect hc M D hD, Finset.sum_sub_distrib]

theorem substitution_exists (hc : (p,n,r) ∈ cuts) {F : Vec d → Vec d}
    (hF : ContDiff ℝ (p+1 : ℕ) F) (y : Vec d) :
    ∃ D : Directions n d, Substitution p D F y := by
  obtain ⟨M,hM⟩ := smooth_taylor_finite (p := p) hF y
  obtain ⟨D,hD⟩ := fixed_directions hc M
  refine ⟨D,fun z => ?_⟩
  have hb := series_bound (bound hc).2.1 D z
  have ht := hb.trans_tendsto (tendsto_id (α := ℝ) (x := 𝓝 0))
  have h := (hM.comp_tendsto ht).trans (hb.norm_left.pow (p+1))
  have hs := scale_bound (p := p) h
  refine (hs.add (high_terms hc M D hD z)).congr_left fun t => ?_
  rw [Function.comp_apply, smul_sub, sub_add_sub_cancel]

#print axioms substitution_exists
end
end Williamson.Certificate.Sufficiency
