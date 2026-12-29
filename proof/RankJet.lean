import RankDet
import Forest
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace Williamson.Rank
open Certificate
noncomputable section
set_option maxHeartbeats 1200000

abbrev Space (r : ℕ) := Fin r → ℝ
variable {r n : ℕ}

/-- An integer gradient, viewed as a real continuous linear map. -/
def lin (d : Fin r → ℤ) : Space r →L[ℝ] ℝ :=
  ∑ j, (d j : ℝ) • ContinuousLinearMap.proj j

theorem lin_apply (d : Fin r → ℤ) (x : Space r) :
    lin d x = ∑ j, (d j : ℝ) * x j := by
  simp [lin, ContinuousLinearMap.sum_apply]

def unitRow (r k : ℕ) : Fin r → ℤ := fun j => if j.val + 1 = k then 1 else 0

/-- An increment along the column k. Columns are numbered starting at 1,
so 0 and k > r both indicate a fixed coefficient. -/
def coeff (k c : ℕ) (x : Space r) := (c : ℝ) + lin (unitRow r k) x

theorem coeff_zero (k c : ℕ) : coeff k c (0 : Space r) = (c : ℝ) := by
  simp [coeff]

theorem coeff_deriv (k c : ℕ) :
    HasStrictFDerivAt (coeff k c) (lin (unitRow r k)) 0 := by
  have h := (hasStrictFDerivAt_const (𝕜 := ℝ) (c : ℝ) (0 : Space r)).fun_add
    (lin (unitRow r k)).hasStrictFDerivAt
  simpa only [zero_add] using h

/-- One and the same integral lift represents the exact value and
gradient over the reals and their reductions modulo the chosen modulus. -/
def Tracks (f : Space r → ℝ) (x : Jet r) : Prop :=
  ∃ (a : ℤ) (d : Fin r → ℤ), f 0 = (a : ℝ) ∧ HasStrictFDerivAt f (lin d) 0 ∧
    (x.v : F) = (a : F) ∧ ∀ j : Fin r, (x.d[j] : F) = (d j : F)

variable {f g : Space r → ℝ} {x y : Jet r}

theorem tracks_const (r a : ℕ) : Tracks (fun _ => (a : ℝ)) (constant r a) := by
  refine ⟨a, 0, by simp, ?_, by simp [constant], ?_⟩
  · have hl : lin (0 : Fin r → ℤ) = 0 := by ext; simp [lin_apply]
    rw [hl]
    exact hasStrictFDerivAt_const _ _
  · intro j
    simp only [constant, get_replicate, Nat.cast_zero, Pi.zero_apply, Int.cast_zero]

theorem Tracks.mul (hf : Tracks f x) (hg : Tracks g y) :
    Tracks (fun u => f u * g u) (mul x y) := by
  obtain ⟨a, da, ha, hda, va, dxa⟩ := hf
  obtain ⟨b, db, hb, hdb, vb, dxb⟩ := hg
  refine ⟨a*b, fun j => a*db j + b*da j, ?_, ?_, ?_, ?_⟩
  · simp only [ha, hb, Int.cast_mul]
  · have h := hda.fun_mul hdb
    rw [ha, hb] at h
    convert h using 1
    ext u
    simp [lin_apply, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_mul]
  · simp only [Rank.mul, ZMod.natCast_mod, Nat.cast_mul, va, vb, Int.cast_mul]
  · intro j
    simp only [Rank.mul, get_ofFn, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add,
      va, vb, dxa, dxb, Int.cast_add, Int.cast_mul]

theorem Tracks.axpy (hf : Tracks f x) (hg : Tracks g y) (k c : ℕ) :
    Tracks (fun u => f u + coeff k c u * g u) (axpy k c x y) := by
  obtain ⟨a, da, ha, hda, va, dxa⟩ := hf
  obtain ⟨b, db, hb, hdb, vb, dxb⟩ := hg
  refine ⟨a+c*b, fun j => da j + c * db j + b * unitRow r k j, ?_, ?_, ?_, ?_⟩
  · simp [ha, hb, coeff_zero]
  · have h := hda.fun_add ((coeff_deriv k c).fun_mul hdb)
    rw [coeff_zero, hb] at h
    convert h using 1
    ext u
    simp [lin_apply, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_assoc, add_mul]
  · simp only [Rank.axpy, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, va, vb,
      Int.cast_add, Int.cast_mul, Int.cast_natCast]
  · intro j
    simp only [Rank.axpy, get_ofFn, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, dxa, dxb,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, unitRow]
    split <;> simp [vb]


theorem tracks_product (z : Space r → Nat → ℝ) (a : Nat → Jet r) (l : List Nat)
    (h : ∀ i ∈ l, Tracks (fun u => z u i) (a i)) :
    Tracks (fun u => mon (z u) l) (product a l) := by
  induction l with
  | nil => simpa [mon, product] using tracks_const r 1
  | cons j l ih =>
    have hj := h j (by simp)
    have htail := ih (fun i hi => h i (by simp [hi]))
    cases l with
    | nil => simpa [mon, product] using hj
    | cons k ks =>
      simpa only [mon, List.map_cons, List.prod_cons, product] using hj.mul htail

def realInput (x : Space r) (p : Input) : ℝ × ℝ :=
  (coeff (2*p.1) p.2.1 x, coeff (2*p.1+1) p.2.2 x)

def Consistent (s : Space r → State Nat ℝ) (a : Jets n r) : Prop :=
  ∀ i : Fin n, Tracks (fun u => (s u).z i.val) a[i].1 ∧
    Tracks (fun u => (s u).v i.val) a[i].2

theorem start_ok (n r : ℕ) : Consistent (fun _ => zero) (start n r) := by
  intro i
  simp only [start, get_replicate, zero]
  have h := tracks_const r 0
  simp only [Nat.cast_zero] at h
  exact ⟨h, h⟩

theorem Consistent.fetch_ok {s : Space r → State Nat ℝ} {a : Jets n r}
    (hs : Consistent s a) {j : ℕ} (hj : j < n) :
    Tracks (fun u => (s u).z j) (fetch a j) := by
  rw [fetch, dif_pos hj]
  exact (hs ⟨j,hj⟩).1

theorem Consistent.advance_ok {T : Children}
    (closed : ∀ i < n, ∀ j ∈ kids T i, j < n)
    {s : Space r → State Nat ℝ} {a : Jets n r} (hs : Consistent s a) (p : Input) :
    Consistent (fun x => stage (force T) (s x) (realInput x p)) (advance T a p) := by
  intro i
  have hf := tracks_product (fun x => (s x).z) (fetch a) (kids T i.val)
    (fun j hj => hs.fetch_ok (closed i.val i.isLt j hj))
  have hw := hf.axpy (hs i).2 (2*p.1) p.2.1
  simp only [add_comm (mon _ _)] at hw
  simp only [advance, get_ofFn, stage, realInput]
  exact ⟨(hs i).1.axpy hw (2*p.1+1) p.2.2, hw⟩

theorem run_ok {T : Children} (closed : ∀ i < n, ∀ j ∈ kids T i, j < n)
    (r : ℕ) (cs : List Input) :
    Consistent (fun x => run (force T) (cs.map (realInput x)))
      (cs.foldl (advance T) (start n r)) := by
  suffices h : ∀ (s : Space r → State Nat ℝ) (a : Jets n r), Consistent s a →
      Consistent (fun x => (cs.map (realInput x)).foldl (stage (force T)) (s x))
        (cs.foldl (advance T) a) from h _ _ (start_ok n r)
  induction cs with
  | nil => exact fun _ _ h => h
  | cons p ps ih =>
    intro s a h
    exact ih _ _ (h.advance_ok closed p)

/-- The output function uses the *original* force, run and child table. -/
def slice (T : Children) (rows : Array ℕ) (cs : List Input) (x : Space r) : Space r :=
  fun i => (run (force T) (cs.map (realInput x))).z (rows[i.val]?.getD 0)

theorem jac_ok {T : Children} (closed : ∀ i < n, ∀ j ∈ kids T i, j < n)
    {rows : Array ℕ} (sel : ∀ i : Fin r, rows[i.val]?.getD 0 < n) (cs : List Input) :
    ∃ D : Matrix (Fin r) (Fin r) ℤ,
      HasStrictFDerivAt (slice T rows cs) (ContinuousLinearMap.pi (fun i => lin (D i))) 0 ∧
      matrix (jac T n r rows cs) = D.map (fun a => (a : F)) := by
  have h := fun i => (run_ok closed r cs).fetch_ok (sel i)
  unfold Tracks at h
  choose a d hd using h
  refine ⟨Matrix.of d, hasStrictFDerivAt_pi'.2 (fun i => ?_), ?_⟩
  · exact (hd i).2.1
  · ext i j
    simp only [matrix, jac, Matrix.of_apply, Matrix.map_apply, get_ofFn]
    exact (hd i).2.2.2 j

#print axioms jac_ok

end
end Williamson.Rank
