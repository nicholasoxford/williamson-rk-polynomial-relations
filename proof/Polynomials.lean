import Reductions
namespace Williamson.Certificate

/-- A polynomial circuit. Its inputs are explicitly restricted to retained indices. -/
inductive Formula (k : List Nat) where
  | input (j : Nat) (h : j ∈ k)
  | constant (a : ℚ)
  | add (a b : Formula k)
  | mul (a b : Formula k)

noncomputable def Formula.eval {k} (z : Nat → ℝ) : Formula k → ℝ
  | .input j _ => z j
  | .constant a => a
  | .add a b => a.eval z + b.eval z
  | .mul a b => a.eval z * b.eval z

def Zeros (rows : Array Row) (z : Nat → ℝ) := ∀ r ∈ rows, ev z r = 0
def HasFormula (rows : Array Row) (k : List Nat) (f : (Nat → ℝ) → ℝ) :=
  ∃ P : Formula k, ∀ z, Zeros rows z → P.eval z = f z

variable {rows : Array Row} {k known : List Nat}
def Express (rows : Array Row) (k known : List Nat) :=
  ∀ i ∈ known, HasFormula rows k (fun z => z i)

theorem mon_formula (e : Express rows k known) (l : List Nat)
    (h : l.all fun j => known.contains j) :
    HasFormula rows k (fun z => mon z l) := by
  induction l with
  | nil => exact ⟨.constant 1, by intros; simp [Formula.eval,mon]⟩
  | cons j l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨p,hp⟩ := e j (by simpa using h.1)
    obtain ⟨q,hq⟩ := ih h.2
    refine ⟨.mul p q, fun z hz => ?_⟩
    rw [Formula.eval,hp z hz,hq z hz]
    simp [mon]

theorem row_formula (e : Express rows k known) (l : Row)
    (h : supported known l) : HasFormula rows k (fun z => ev z l) := by
  induction l with
  | nil => exact ⟨.constant 0, by intros; simp [Formula.eval,ev]⟩
  | cons t l ih =>
    obtain ⟨c,m⟩ := t
    simp only [supported,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    obtain ⟨p,hp⟩ := ih h.2
    rcases h.1 with h0|hm
    · exact ⟨p,fun z hz => by simp [hp z hz,ev,h0]⟩
    · obtain ⟨q,hq⟩ := mon_formula e m hm
      refine ⟨.add (.mul (.constant c) q) p, fun z hz => ?_⟩
      simp only [Formula.eval, Rat.cast_intCast, hp z hz, hq z hz, ev]

theorem construct (n : Nat) (ss : List Step) (known : List Nat)
    (e : Express rows k known) (v : verify rows n known ss) :
    ∀ j < n, HasFormula rows k (fun z => z j) := by
  induction ss generalizing known with
  | nil =>
    rw [verify] at v
    intro j hj
    exact e j (by simpa using List.all_eq_true.mp v j (List.mem_range.mpr hj))
  | cons s ss ih =>
    simp only [verify,Bool.and_eq_true,bne_iff_ne] at v
    obtain ⟨p,hp⟩ := row_formula e _ v.1.2
    apply ih _ _ v.2
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · refine ⟨.mul (.constant ((-(s.coeff : ℚ))⁻¹)) p, fun z hz => ?_⟩
      have ne : (s.coeff : ℝ) ≠ 0 := by exact_mod_cast v.1.1
      simp only [Formula.eval,hp z hz,insert_ev,blend_zero z rows hz]
      simp only [Rat.cast_inv,Rat.cast_neg,Rat.cast_intCast,Int.cast_neg,mon,
        List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,add_zero]
      rw [← mul_assoc,inv_mul_cancel₀ (neg_ne_zero.mpr ne),one_mul]
    · exact e _ hj

theorem polynomial_recovery {n r : Nat} (h : (n,r) ∈ counts) (i : Nat) (hi : i < n) :
    ∃ P : Formula (keep n), ∀ cs : List (ℝ × ℝ),
      P.eval (run (force table) cs).z = (run (force table) cs).z i := by
  have hv : validator n r = true := List.all_eq_true.mp all_checked (n,r) h
  simp only [validator,Bool.and_eq_true] at hv
  have first : Express (checkedRows table) (keep n) (keep n) :=
    fun j hj => ⟨.input j hj,fun _ _ => rfl⟩
  obtain ⟨p,hp⟩ := construct n _ _ first hv.2 i hi
  exact ⟨p, fun cs => hp _ (rows_ok table cs)⟩

#print axioms construct
#print axioms polynomial_recovery
end Williamson.Certificate
