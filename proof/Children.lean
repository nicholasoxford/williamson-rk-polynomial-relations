import TableFlow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
A tuple of child indices within an order cut determines a parent whenever
its total degree fits in the cut. Repeated children are retained.
-/
namespace Williamson.Certificate.Sufficiency
open Enumeration Necessity
noncomputable section

def degree {n m : ℕ} (a : Fin m → Fin n) : ℕ :=
  1 + ∑ k, wt (a k).val

def parent {n m : ℕ} (a : Fin m → Fin n) : ℕ :=
  pack (List.ofFn fun k => (a k).val)

theorem degree_pos {n m : ℕ} (a : Fin m → Fin n) : 0 < degree a := by
  unfold degree
  omega

theorem parent_data {p n r m : ℕ} (hc : (p,n,r) ∈ cuts) (a : Fin m → Fin n)
    (ha : degree a ≤ p) :
    parent a < n ∧ wt (parent a) = degree a ∧
      (∀ k, (a k).val < parent a) ∧
      ∀ z : ℕ → ℝ, force table z (parent a) = ∏ k, z (a k).val := by
  obtain ⟨hp,hn,_,hcut⟩ := bound hc
  let ts := List.ofFn fun k => representative (a k).val
  have hcode : ts.map code = List.ofFn fun k => (a k).val := by
    unfold ts
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun k => (row ((a k).isLt.trans_le hn)).2.1)
  have hdeg : 1 + (ts.map vertices).sum = degree a := by
    unfold ts degree
    rw [List.map_ofFn, List.sum_ofFn]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun k _ =>
      (row ((a k).isLt.trans_le hn)).2.2.1)
  have ht : vertices (.node ts) ≤ 11 := by
    rw [vertices, hdeg]
    exact ha.trans hp
  have h := packed ts ht
  simp only [Packed, hcode, hdeg] at h
  obtain ⟨hi, hw, _, hperm⟩ := h
  refine ⟨(hcut _ hi).mpr (hw.le.trans ha), hw, ?_, ?_⟩
  · intro k
    exact child_lt hi (hperm.mem_iff.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩))
  · intro z
    unfold force mon parent
    rw [(hperm.map z).prod_eq, List.map_ofFn, List.prod_ofFn]
    rfl

#print axioms parent_data
end
end Williamson.Certificate.Sufficiency
