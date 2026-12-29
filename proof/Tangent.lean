import Forest
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
namespace Williamson.Certificate
noncomputable section
set_option maxHeartbeats 1000000

def dmon (z dz : Nat → ℝ) : List Nat → ℝ
  | [] => 0
  | j::l => dz j * mon z l + z j * dmon z dz l

theorem diff_mon (z : ℝ → Nat → ℝ) (dz : Nat → ℝ) (t : ℝ)
    (h : ∀ i, HasDerivAt (fun u => z u i) (dz i) t) (l : List Nat) :
    HasDerivAt (fun u => mon (z u) l) (dmon (z t) dz l) t := by
  induction l with
  | nil => simpa [mon,dmon] using hasDerivAt_const t (1:ℝ)
  | cons j l ih => simpa only [mon,dmon,List.map_cons,List.prod_cons] using (h j).fun_mul ih

abbrev S := State Nat ℝ
abbrev Pair := ℝ × ℝ
def tangent (T : Table) (x dx : S) (p dp : Pair) : S :=
  let w := (stage (force T) x p).v
  let dw := fun i => dp.1*x.v i + p.1*dx.v i + dmon x.z dx.z (kids T i)
  ⟨fun i => dx.z i + (dp.2*w i + p.2*dw i), dw⟩

def Tracks (x : ℝ → S) (dx : S) (t : ℝ) :=
  ∀ i, HasDerivAt (fun u => (x u).z i) (dx.z i) t ∧
       HasDerivAt (fun u => (x u).v i) (dx.v i) t

theorem diff_stage (T : Table) (x : ℝ → S) (dx : S) (p : ℝ → Pair) (dp : Pair)
    (t : ℝ) (hx : Tracks x dx t)
    (ha : HasDerivAt (fun u => (p u).1) dp.1 t)
    (hb : HasDerivAt (fun u => (p u).2) dp.2 t) :
    Tracks (fun u => stage (force T) (x u) (p u)) (tangent T (x t) dx (p t) dp) t := by
  intro i
  have hw := (ha.fun_mul (hx i).2).fun_add
    (diff_mon (fun u => (x u).z) dx.z t (fun j => (hx j).1) (kids T i))
  exact ⟨(hx i).1.fun_add (hb.fun_mul hw), hw⟩

/-- Differentiate every coordinate along any list of differentiable
    coefficient paths, including paths on which some factors vanish. -/
def propagate (T : Table) (t : ℝ) (a : S × S) (c : (ℝ → Pair) × Pair) : S × S :=
  (stage (force T) a.1 (c.1 t), tangent T a.1 a.2 (c.1 t) c.2)

theorem diff_run (T : Table) (t : ℝ) (l : List ((ℝ → Pair) × Pair))
    (h : ∀ c ∈ l, HasDerivAt (fun u => (c.1 u).1) c.2.1 t ∧
      HasDerivAt (fun u => (c.1 u).2) c.2.2 t) :
    Tracks (fun u => run (force T) (l.map fun c => c.1 u))
      (l.foldl (propagate T t) (zero,zero)).2 t := by
  have gen (x : ℝ → S) (dx : S) (hx : Tracks x dx t) :
      Tracks (fun u => (l.map fun c => c.1 u).foldl (stage (force T)) (x u))
        (l.foldl (propagate T t) (x t,dx)).2 t := by
    induction l generalizing x dx with
    | nil => exact hx
    | cons c l ih =>
      have hc := h c (by simp)
      exact ih (fun b hb => h b (by simp [hb])) _ _ (diff_stage T x dx c.1 c.2 t hx hc.1 hc.2)
  exact gen (fun _ => zero) zero (fun _ => ⟨hasDerivAt_const t (0:ℝ),hasDerivAt_const t (0:ℝ)⟩)

#print axioms diff_run
end
end Williamson.Certificate
