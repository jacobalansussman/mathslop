import Lean
import Init.Data.Rat
namespace OverlapCert
structure Entry where
  q : Nat
  w : Nat
  z : Rat
  zp : Rat
  d : Nat
  c : Nat
deriving Repr
structure Row where
  p : Nat
  w : Nat
  z : Rat
  cutoff : Nat
  evenMax : Rat
  oddMax : Rat
  orders : List Entry
deriving Repr
structure Cert where
  L : Nat
  B : Nat
  h : Nat
  C : Nat
  threshold : Nat
  rows : List Row
deriving Repr
def scale : Nat := 1000000
def valFuel (q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, n => if n > 0 && n % q == 0 then 1 + valFuel q fuel (n/q) else 0
def val (q n : Nat) : Nat := valFuel q (n.log2+1) n
def primeCheck (p : Nat) : Bool :=
  p ≥ 2 && ((List.range p).drop 2).all (fun d => p % d != 0)
def orderCheck (p : Nat) (e : Entry) : Bool :=
  e.q != p && e.d > 0 && (e.q-1) % e.d == 0 &&
  p^e.d % e.q == 1 &&
  ((List.range e.d).drop 1).all (fun j => e.d % j != 0 || p^j % e.q != 1) &&
  e.c == (if e.d == 1 then 0 else val e.q (p^e.d-1))
def admissible (p a : Nat) : Bool := a % 2 == 0 || (p % 4 == 1 && a % 4 == 1)
def modelVal (e : Entry) (a : Nat) : Nat :=
  if (a+1) % e.d == 0 then e.c + val e.q (a+1) else 0
def modelData (r : Row) (a : Nat) : Nat × Rat := Id.run do
  let mut t := 1
  let mut f : Rat := 1
  for e in r.orders do
    let v := modelVal e a
    if v > 0 then
      t := t * e.q^v
      f := f * ((e.w : Rat) / scale)^v
      if v % 2 == 1 then f := f * e.z / e.zp^2
  return (t,f)
def modelSupport (r : Row) (a : Nat) : Nat := Id.run do
  let mut t := 1
  for e in r.orders do
    let v := modelVal e a
    if v > 0 then t := t * e.q^v
  return t
def localCheck (B h : Nat) (r : Row) (a : Nat) : Bool := Id.run do
  if !admissible r.p a then return true
  let t := modelSupport r a
  if r.p^(B-2)*t^B ≤ 4^a then return true
  let (_,f) := modelData r a
  let x : Rat := (r.p : Rat)^(2*(a-1)) / ((r.w : Rat)/scale)^a *
    (if a % 2 == 1 then r.z else 1) * f *
    (((r.p : Rat)^a*(r.p-1))/((r.p : Rat)^(a+1)-1))^h
  return x ≤ (if a % 2 == 0 then r.evenMax else r.oddMax)
def tailK (B : Nat) (r : Row) : Nat :=
  r.p^(B-2) * (r.orders.map (fun e => e.q^(B*e.c))).prod
def rowCheck (B h : Nat) (r : Row) : Bool :=
  r.evenMax ≥ 1 && r.oddMax ≥ 1 &&
  r.cutoff ≥ 4 && tailK B r*(r.cutoff+1)^B ≤ 4^r.cutoff &&
  (r.cutoff+2)^B < 4*(r.cutoff+1)^B &&
  r.orders.all (orderCheck r.p) &&
  ((List.range r.cutoff).drop 1).all (localCheck B h r)
def coverageCheck (c : Cert) : Bool :=
  (c.B == 4 || c.B == 5) &&
  c.rows.map (·.p) == ((List.range (c.L+1)).filter (fun p => p > 2 && primeCheck p)) &&
  c.rows.all (fun r =>
    ((2*r.p)^2 : Nat) ≤ (r.w : Rat)/scale &&
    1 ≤ r.z && r.z ≤ (r.w : Rat)/scale &&
    (r.w : Rat)/scale*r.z ≤ (r.p : Rat)^c.B &&
    r.orders.map (·.q) == (c.rows.map (·.p)).filter (· != r.p) &&
    r.orders.all (fun e => 1 ≤ e.zp &&
      c.rows.any (fun s => s.p == e.q && s.w == e.w && s.z == e.z)) &&
    r.z == (c.rows.map (fun s =>
      ((s.orders.find? (fun e => e.q == r.p)).map (·.zp)).getD 1)).prod)
def globalBound (c : Cert) : Rat :=
  (c.rows.map (·.evenMax)).prod *
    (c.rows.map (fun r => r.oddMax/r.evenMax)).foldl max 1 * 2^(max c.h c.B)
def boundCheck (c : Cert) : Bool :=
  globalBound c ≤ (c.C : Rat)^2 &&
  (if c.B == 4 then c.C*c.threshold ≤ 10^16
   else c.C^2*c.threshold ≤ 10^32)
end OverlapCert
