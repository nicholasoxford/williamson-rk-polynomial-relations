import RelationIdeal

/-! A universal relation holds at every real zero of the generated rows,
including the exact targets. The proof never assumes a method attains them. -/
namespace Williamson.Rank
open Certificate MvPolynomial
noncomputable section
set_option maxHeartbeats 1400000

variable {n r : ℕ} (h : (n,r) ∈ counts)

theorem circuit_polynomial (f : Formula (keep n)) :
    ∃ P : Pol r, ∀ z : ℕ → ℝ, aeval (fun i => z (indexOfGenerator h i)) P = f.eval z := by
  induction f with
  | input j hj =>
    have hl : (keep n).toArray.size = r := by
      rw [List.size_toArray]
      exact (order_reduction h []).1
    obtain ⟨i, hi, hij⟩ := Array.mem_iff_getElem.mp
      (show j ∈ (keep n).toArray by simpa using hj)
    let k : Fin r := ⟨i,hi.trans_eq hl⟩
    have e : (indexOfGenerator h k).val = j := by
      change (keep n).toArray[i]?.getD 0 = j
      rw [Array.getElem?_eq_getElem hi, Option.getD_some, hij]
    exact ⟨X k,fun z => by rw [aeval_X,e,Formula.eval]⟩
  | constant q =>
    exact ⟨C q,fun z => by simp [Formula.eval]⟩
  | add _ _ h1 h2 =>
    obtain ⟨p,hp⟩ := h1
    obtain ⟨q,hq⟩ := h2
    exact ⟨p+q,fun z => by rw [map_add,hp,hq,Formula.eval]⟩
  | mul _ _ h1 h2 =>
    obtain ⟨p,hp⟩ := h1
    obtain ⟨q,hq⟩ := h2
    exact ⟨p*q,fun z => by rw [map_mul,hp,hq,Formula.eval]⟩

theorem evaluation_point (P : Pol r) (cs : AnyMethod) :
    (presentation h P).val cs = aeval (fun i => weight (indexOfGenerator h i) cs) P := by
  let e := Pi.evalAlgHom ℚ (fun _ : AnyMethod => ℝ) cs
  change e (aeval (generators n r) P) = _
  rw [MvPolynomial.comp_aeval_apply]
  rfl

theorem solution_on_zeros (j : Fin n) (z : ℕ → ℝ) (hz : Zeros (checkedRows table) z) :
    aeval (fun i => z (indexOfGenerator h i)) (solution h j) = z j := by
  have hv : validator n r = true := List.all_eq_true.mp all_checked (n,r) h
  simp only [validator,Bool.and_eq_true] at hv
  have first : Express (checkedRows table) (keep n) (keep n) :=
    fun i hi => ⟨.input i hi,fun _ _ => rfl⟩
  obtain ⟨f,hf⟩ := construct n _ _ first hv.2 j j.isLt
  obtain ⟨p,hp⟩ := circuit_polynomial h f
  have es : solution h j = p := by
    apply (presentation h).injective
    rw [solution,AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    funext cs
    rw [evaluation_point]
    exact ((hp (run (force table) cs.val).z).trans (hf _ (rows_ok table cs.val))).symm
  rw [es,hp,hf z hz]

include h in
theorem universal_on_zeros (P : Pol n)
    (univ : ∀ cs : AnyMethod, aeval (fun i : Fin n => weight i cs) P = 0)
    (z : ℕ → ℝ) (hz : Zeros (checkedRows table) z) :
    aeval (fun i : Fin n => z i) P = 0 := by
  have hk := (vanishes_iff h P).mp univ
  rw [← relation_ideal h,RingHom.mem_ker,evaluate_split h] at hk
  have hP : aeval (solution h) P = 0 := by
    apply (presentation h).injective
    rw [map_zero]
    exact Subtype.ext hk
  have e := congrArg (aeval (fun j => z (indexOfGenerator h j))) hP
  rw [MvPolynomial.comp_aeval_apply,map_zero] at e
  simpa only [solution_on_zeros h _ z hz] using e

include h in
theorem universal_on_targets (P : Pol n)
    (univ : ∀ cs : AnyMethod, aeval (fun i : Fin n => weight i cs) P = 0) :
    aeval (fun i : Fin n => exactR i) P = 0 := by
  apply universal_on_zeros h P univ exactR
  intro row hr
  have h1 : ev exactQ row = 0 := of_decide_eq_true
    (List.all_eq_true.mp exact_checked row (by simpa using hr))
  change ev (fun j => (exactQ j : ℝ)) row = 0
  rw [← cast_ev,h1,Rat.cast_zero]

#print axioms solution_on_zeros
#print axioms universal_on_targets
end
end Williamson.Rank
