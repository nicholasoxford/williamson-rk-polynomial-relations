import Std
/-! Integer interval replay independent of Arb. Endpoints have denominator 10^120.
    A supplied approximate inverse is tested against the entire Jacobian box. -/
namespace Boxes
def scale : Int := 10^120
def radius : Int := 10^78
structure I where
  lo : Int
  hi : Int
  deriving Inhabited, Repr

def pt (n : Int) : I := ⟨n,n⟩
def divOut (a b d : Int) : I := ⟨a/d,-((-b)/d)⟩
def rat (a b : Int) := divOut (a*scale) (a*scale) b
def times (x y : I) : I :=
  let a := x.lo*y.lo
  let b := x.hi*y.lo
  let c := x.lo*y.hi
  let d := x.hi*y.hi
  divOut (min (min a b) (min c d)) (max (max a b) (max c d)) scale
instance : Add I := ⟨fun x y => ⟨x.lo+y.lo,x.hi+y.hi⟩⟩
instance : Neg I := ⟨fun x => ⟨-x.hi,-x.lo⟩⟩
instance : Mul I := ⟨times⟩
instance : OfNat I 0 := ⟨pt 0⟩
instance : OfNat I 1 := ⟨pt scale⟩
def mag (x : I) := max (-x.lo) x.hi

structure Jet where
  val : I
  grad : Array I
  deriving Inhabited
def konst (n : Nat) (x : I) : Jet := ⟨x,Array.replicate n 0⟩
instance : Add Jet := ⟨fun x y => ⟨x.val+y.val,x.grad.zipWith (· + ·) y.grad⟩⟩
instance : Mul Jet := ⟨fun x y =>
  ⟨x.val*y.val,x.grad.zipWith (fun a b => x.val*b + a*y.val) y.grad⟩⟩

structure Method where
  order : Nat
  re : Nat
  im : Nat
  active : Array Nat
  xs : Array Int
  inv : Array (Array Int)
  deriving Inhabited

def readInts (l : String) := ((l.trim.splitOn " ").map String.toInt!).toArray
def parse (s : String) : Method :=
  let lines := ((s.splitOn "\n").map readInts).toArray
  ⟨lines[0]![0]!.toNat,lines[0]![1]!.toNat,lines[0]![2]!.toNat,
   lines[1]!.map Int.toNat,lines[2]!,lines.extract 3 lines.size⟩

def tables := ((include_str "data/boxes.txt").trim.splitOn "\n\n").map parse
def child := (((include_str "data/children.txt").trim.splitOn "\n").take 37).map
  (fun s => ((readInts s).toList.tail.map Int.toNat))
def gamma := child.foldl (fun (a : Array (Nat × Nat)) m =>
  let v := m.map (fun i => a[i]!)
  let n := 1 + (v.map Prod.fst).sum
  a.push (n, n * ((v.map Prod.snd).foldl (· * ·) 1))) #[]

def inputs (m : Method) (r : Int) : Array Jet := Id.run do
  let dim := m.active.size
  let mut v := m.xs.map fun a => konst dim (pt a)
  for j in [:dim] do
    let i := m.active[j]!
    let a := m.xs[i]!
    v := v.set! i ⟨⟨a-r,a+r⟩,(Array.replicate dim 0).set! j 1⟩
  return v

def residual (m : Method) (r : Int) : Array Jet := Id.run do
  let vals := inputs m r
  let n := if m.order == 6 then 37 else 17
  let s := (vals.size+1)/2
  let dim := m.active.size
  let mut z := Array.replicate n (konst dim 0)
  let mut v := z
  for i in [:s] do
    let a := if i==0 then konst dim 0 else vals[s+i-1]!
    let b := vals[i]!
    let old := z
    for j in [:n] do
      let f := (child[j]!).foldl (fun t k => t * old[k]!) (konst dim 1)
      let w := a * v[j]! + f
      v := v.set! j w
      z := z.set! j (old[j]! + b*w)
  let mut out := #[]
  for j in [:n] do
    if j != 30 && j != 32 then
      out := out.push (z[j]! + konst dim (rat (-1) gamma[j]!.2))
  return out

def bounds (m : Method) : Int × Int := Id.run do
  let f := residual m 0
  let jac := residual m radius
  let d := m.active.size
  let mut eta := 0
  let mut rho := 0
  for i in [:d] do
    let mut g : I := 0
    let mut row : Array I := (Array.replicate d 0).set! i 1
    for k in [:d] do
      let c := pt m.inv[i]![k]!
      g := g + c * f[k]!.val
      row := row.zipWith (fun u t => u + (-c)*t) jac[k]!.grad
    eta := max eta (mag g)
    rho := max rho (row.foldl (fun v e => v + mag e) 0)
  return (eta,rho)

def polynomial (m : Method) : Array I := Id.run do
  let x := (inputs m radius).map Jet.val
  let s := (x.size+1)/2
  let mut v : Array I := Array.replicate (s+1) 0
  let mut p := v.set! 0 1
  for i in [:s] do
    let a := if i==0 then 0 else x[s+i-1]!
    for jj in [:s] do
      let j := s-jj
      let w := a*v[j]! + p[j-1]!
      v := v.set! j w
      p := p.set! j (p[j]! + x[i]!*w)
  return p

def fact (n : Nat) := (List.range n).foldl (fun x y => x*(y+1)) 1
def bin (n k : Nat) : Int := (fact n / (fact k * fact (n-k)) : Nat)
def bern (q : Array I) (l : I) : Array I := Id.run do
  let d := q.size-1
  let mut c : Array I := Array.replicate q.size 0
  let mut t : I := 1
  for i in [:q.size] do
    for k in [i:q.size] do
      c := c.set! k (c[k]! + q[i]!*t*rat (bin k i) (bin d i))
    t := t*l
  return c

def negative : Nat → Array I → Bool
  | 0, v => v.all fun x => x.hi < 0
  | n+1, v => Id.run do
    if v.all (fun x => x.hi < 0) then return true
    let mut u := v
    let mut left : Array I := #[]
    let mut right : Array I := #[]
    for _ in [:v.size] do
      left := left.push u[0]!
      right := right.push u[u.size-1]!
      u := u.zipWith (fun a b => (a+b)*rat 1 2) (u.extract 1 u.size)
    return negative n left && negative n right.reverse

def axis (m : Method) : Bool := Id.run do
  let z := polynomial m
  let d := m.order + 1
  let defect := z[d]! + rat (-1) (fact d)
  if defect.lo ≤ 0 && 0 ≤ defect.hi then return false
  let mut u : Array I := Array.replicate (2*z.size-1) 0
  let mut v : Array I := Array.replicate z.size 0
  for i in [:z.size] do
    for j in [:z.size] do
      let a := z[i]!*z[j]!
      let k := i+j
      u := u.set! k (u[k]! + if k%2==0 then a else -a)
      if k%2==0 then
        v := v.set! (k/2) (v[k/2]! + if (k/2+j)%2==0 then a else -a)
  return negative 6 (bern (u.extract 1 u.size) (rat m.re 100)) &&
    negative 6 (bern (v.extract (m.order/2+1) v.size) (rat (m.im*m.im) 10000))

def valid (m : Method) : Bool :=
  let d := m.active.size
  let b := bounds m
  (m.order == 5 && d == 17 || m.order == 6 && d == 35) &&
  m.xs.size%2 == 1 && m.active.toList.eraseDups.length == d &&
  m.active.all (· < m.xs.size) && m.inv.size == d && m.inv.all (·.size == d) &&
  b.1 < 10^36 && b.2 < 10^93 && axis m

def summary := tables.map (fun m => ((m.xs.size+1)/2,m.order,m.re,m.im))
def good := summary == [(9,5,320,170),(10,5,410,178),(18,6,600,450),(19,6,750,900),(20,6,810,460)]
    && tables.all valid
end Boxes
