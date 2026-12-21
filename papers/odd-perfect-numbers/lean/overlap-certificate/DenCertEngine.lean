import Lean
import Init.Data.Rat

namespace DenCert
structure OrdEntry where
  q : Nat
  w : Nat
  d : Nat
  c : Nat
deriving Repr
structure Row where
  p : Nat
  w : Nat
  cutoff : Nat
  evenMax : Rat
  oddMax : Rat
  orders : List OrdEntry
deriving Repr

def valFuel (q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, n => if n > 0 && n % q == 0 then 1 + valFuel q fuel (n/q) else 0
def val (q n : Nat) : Nat := valFuel q (n.log2+1) n

def primeCheck (p : Nat) : Bool :=
  p ≥ 2 && ((List.range p).drop 2).all (fun d => p % d != 0)

def orderCheck (p : Nat) (e : OrdEntry) : Bool :=
  e.q != p && e.d > 0 && (e.q-1) % e.d == 0 &&
  p^e.d % e.q == 1 &&
  ((List.range e.d).drop 1).all (fun j => e.d % j != 0 || p^j % e.q != 1) &&
  e.c == (if e.d == 1 then 0 else val e.q (p^e.d-1))

def tailK (r : Row) : Nat :=
  (r.orders.map (fun e => e.q^(3*e.c))).prod

def admissible (p a : Nat) : Bool := a % 2 == 0 || (p % 4 == 1 && a % 4 == 1)

/-- Computes the order/LTE model, not the divisor sum itself. -/
def modelData (r : Row) (a : Nat) : Nat × Nat × Nat := Id.run do
  let mut z := 1
  let mut numerator := 1
  let mut count := 0
  for e in r.orders do
    if (a+1) % e.d == 0 then
      let v := e.c + val e.q (a+1)
      z := z * e.q^v
      numerator := numerator * e.w^v
      count := count + v
  return (z,numerator,count)

def localCheck (r : Row) (a : Nat) : Bool := Id.run do
  if !admissible r.p a then return true
  let (z,n,c) := modelData r a
  if z^3 ≤ r.p*2^a then return true
  let t : Rat := ((r.p^(a-1)*1000^a*n : Nat) : Rat) / ((r.w^a*1000^c : Nat) : Rat)
  return t ≤ (if a % 2 == 0 then r.evenMax else r.oddMax)

def rowCheck (r : Row) : Bool :=
  primeCheck r.p && r.p > 2 && r.p ≤ 1000 &&
  2000*r.p ≤ r.w && r.w ≤ 1000*r.p^3 &&
  r.evenMax ≥ 1 && r.oddMax ≥ 1 &&
  r.cutoff ≥ 4 && tailK r*(r.cutoff+1)^3 ≤ r.p*2^r.cutoff &&
  r.orders.all (orderCheck r.p) &&
  ((List.range r.cutoff).drop 1).all (localCheck r)

def coverageCheck (rs : List Row) : Bool :=
  let ps := ((List.range 1001).filter (fun p => p > 2 && primeCheck p))
  rs.map (·.p) == ps &&
  rs.all (fun r => r.orders.map (·.q) == ps.filter (· != r.p) &&
    r.orders.all (fun e => rs.any (fun s => s.p == e.q && s.w == e.w)))

def globalBound (rs : List Row) : Rat :=
  (rs.map (·.evenMax)).prod *
    (rs.map (fun r => r.oddMax/r.evenMax)).foldl max 1

end DenCert

