import Std

/-!
An executable modular derivative and minor computation. The companion
files prove soundness for this code, as distinct from the independent
UInt64 program in Minors.lean. All arithmetic here uses unbounded naturals.
-/

namespace Williamson.Rank

def modulus : Nat := 1000003

/-- A value and the derivatives in the selected coordinate directions. -/
structure Jet (r : Nat) where
  v : Nat
  d : Vector Nat r

variable {r n : Nat}

def constant (r a : Nat) : Jet r := ⟨a, Vector.replicate r 0⟩

@[inline] def mul (a b : Jet r) : Jet r :=
  ⟨a.v * b.v % modulus, Vector.ofFn fun j =>
    (a.v * b.d[j] + b.v * a.d[j]) % modulus⟩

/-- f + c * g, where c varies in direction k (columns numbered from
one). Use k = 0 for A₁, and k > r for any omitted column. -/
@[inline] def axpy (k c : Nat) (f g : Jet r) : Jet r :=
  ⟨(f.v + c * g.v) % modulus, Vector.ofFn fun j =>
    (f.d[j] + c * g.d[j] + if j.val + 1 = k then g.v else 0) % modulus⟩

def product (z : Nat → Jet r) : List Nat → Jet r
  | [] => constant r 1
  | [j] => z j
  | j :: k :: js => mul (z j) (product z (k :: js))

/-- Stage index (zero based), A, B. -/
abbrev Input := Nat × Nat × Nat

def inputs (s : Nat) : List Input :=
  go s 0 1 where
  go : Nat → Nat → Nat → List Input
    | 0, _, _ => []
    | n+1, i, seed =>
      let u := seed * 16807 % 2147483647
      let v := u * 16807 % 2147483647
      (i, if i = 0 then 0 else u % 29 + 1, v % 29 + 1) :: go n (i+1) v

abbrev Jets (n r : Nat) := Vector (Jet r × Jet r) n
abbrev Square (r : Nat) := Vector (Vector Nat r) r
abbrev Children := Array (List Nat)

def fetch (a : Jets n r) (k : Nat) : Jet r :=
  if h : k < n then a[k].1 else constant r 0

def advance (T : Children) (a : Jets n r) (p : Input) : Jets n r :=
  Vector.ofFn fun i =>
    let f := product (fetch a) (T[i.val]?.getD [])
    let w := axpy (2*p.1) p.2.1 f a[i].2
    (axpy (2*p.1+1) p.2.2 a[i].1 w, w)

def start (n r : Nat) : Jets n r := Vector.replicate n (constant r 0, constant r 0)

def jac (T : Children) (n r : Nat) (rows : Array Nat) (cs : List Input) : Square r :=
  let a := cs.foldl (advance T) (start n r)
  Vector.ofFn fun i => (fetch a (rows[i.val]?.getD 0)).d

/-- This is only a hint. Every putative inverse is checked before use. -/
def invHint (x : Nat) : Nat := go 20 x (modulus-2) 1 where
  go : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, a => a
    | n+1, y, k, a =>
      go n (y*y % modulus) (k/2) (if k%2 = 0 then a else a*y % modulus)

def next (a : Square (r+1)) (u : Nat) : Square r :=
  let head := a[0]
  Vector.ofFn fun i =>
    let row := a[i.succ]
    let c := modulus - row[0]*u % modulus
    Vector.ofFn fun j => (row[j.succ] + c * head[j.succ]) % modulus

/-- No row swaps. A failed pivot gives 0, which cannot certify rank. -/
def gauss : (r : Nat) → Square r → Nat → Nat
  | 0, _, d => d
  | r+1, a, d =>
    let x := a[0][0]
    let u := invHint x
    if x*u % modulus = 1 then gauss r (next a u) (d*x % modulus) else 0

def residue (T : Children) (n r : Nat) (rows : Array Nat) : Nat :=
  gauss r (jac T n r rows (inputs ((r+2)/2))) 1

end Williamson.Rank
