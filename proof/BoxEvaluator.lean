import Boxes
import Reductions

/-!
A dimension-indexed interval checker using the supplied method tables,
the original outward-rounded scalar operations and the same tree prefix
as the polynomial reduction. It computes both the reduced residual and
the next chain residual. The soundness proof is in the companion modules.
-/

namespace Boxes.Validated
open Williamson.Certificate

structure J (d : Nat) where
  val : I
  grad : Vector I d

variable {d : Nat}

def constJ (d : Nat) (x : I) : J d := ⟨x, Vector.replicate d 0⟩
def addJ (x y : J d) : J d := ⟨x.val + y.val, Vector.ofFn fun j => x.grad[j] + y.grad[j]⟩
def mulJ (x y : J d) : J d :=
  ⟨x.val * y.val, Vector.ofFn fun j => x.val * y.grad[j] + y.val * x.grad[j]⟩

def monJ (z : Nat → J d) : List Nat → J d
  | [] => constJ d 1
  | i :: l => mulJ (z i) (monJ z l)

abbrev dim (m : Method) := m.active.size
def steps (m : Method) := (m.xs.size + 1)/2
def ntrees (m : Method) := if m.order = 6 then 37 else 17
def chain (m : Method) := if m.order = 6 then 84 else 36
def row (m : Method) (i : Fin (dim m)) :=
  (keep (ntrees m)).toArray[i.val]?.getD 0
def denom (j : Nat) : Int := (((metadata table)[j]?.getD (0,0)).2 : Nat)
def center (m : Method) (k : Nat) := m.xs[k]?.getD 0
def entry (m : Method) (i j : Fin (dim m)) :=
  ((m.inv[i.val]?.getD #[])[j.val]?).getD 0
def direction (m : Method) (k : Nat) : Option (Fin (dim m)) :=
  (List.finRange (dim m)).find? fun j => m.active[j] == k

def varJ (m : Method) (w : Int) (k : Nat) : J (dim m) :=
  let a := center m k
  match direction m k with
  | none => constJ _ (pt a)
  | some i => ⟨⟨a-w,a+w⟩, Vector.ofFn fun j => if i = j then 1 else 0⟩

def pairJ (m : Method) (w : Int) (i : Nat) : J (dim m) × J (dim m) :=
  (if i = 0 then constJ _ 0 else varJ m w (steps m + i - 1), varJ m w i)

/-- 85 entries suffice to include the next linear chain even for order six. -/
abbrev StateJ (d : Nat) := Vector (J d × J d) 85

def getJ (x : StateJ d) (j : Nat) :=
  if h : j < 85 then x[j].1 else constJ d 0

def stageJ (x : StateJ d) (ab : J d × J d) : StateJ d :=
  Vector.ofFn fun i =>
    let f := monJ (getJ x) (kids table i.val)
    let v := addJ (mulJ ab.1 x[i].2) f
    (addJ x[i].1 (mulJ ab.2 v), v)

def runJ (m : Method) (w : Int) : StateJ (dim m) :=
  ((List.range (steps m)).map (pairJ m w)).foldl stageJ
    (Vector.replicate 85 (constJ _ 0, constJ _ 0))

def errorJ (x : StateJ d) (j : Nat) :=
  addJ (getJ x j) (constJ _ (rat (-1) (denom j)))

def errors (m : Method) (x : StateJ (dim m)) : Vector (J (dim m)) (dim m) :=
  Vector.ofFn fun i => errorJ x (row m i)

def isum (x : Fin d → I) := (List.finRange d).foldr (fun i z => x i + z) 0

abbrev Errors (d : Nat) := Vector (J d) d

def move (m : Method) (v : Errors (dim m)) (i : Fin (dim m)) :=
  isum fun k => pt (entry m i k) * v[k].val

def gap (m : Method) (v : Errors (dim m)) (i j : Fin (dim m)) :=
  (if i = j then (1 : I) else 0) + -(isum fun k => pt (entry m i k) * v[k].grad[j])

def rowMag (m : Method) (v : Errors (dim m)) (i : Fin (dim m)) :=
  (List.ofFn fun j => mag (gap m v i j)).sum

def check (m : Method) : Bool :=
  let p := runJ m radius
  let b := errors m p
  let a := errors m (runJ m 0)
  m.xs.size == 2*steps m - 1 && (m.order == 5 || m.order == 6) &&
  decide ((ntrees m, dim m) ∈ counts) &&
  (List.finRange (dim m)).all (fun i =>
     direction m m.active[i] == some i && decide (m.active[i] < m.xs.size)) &&
  decide (0 < (errorJ p (chain m)).val.lo) &&
  (List.finRange (dim m)).all (fun i => decide (mag (move m a i) ≤ 10^36)) &&
  (List.finRange (dim m)).all (fun i => decide (rowMag m b i ≤ 10^93))

def tableCheck :=
  (List.range 85).all fun i =>
    (kids table i).all (fun j => j < 85) && decide (0 < denom i)

end Boxes.Validated
