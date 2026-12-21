import Lean

namespace OPNTable

def D : Nat := 10^15
def X : Nat := 4000000
def mantissa (n m : Nat) : Nat := Id.run do
  let a := n-m
  let b := n+m
  let mut t := D*a/b
  let mut s := 0
  for i in [0:15] do
    s := s+2*t/(2*i+1)
    t := t*a^2/b^2
  return s
def logs (n : Nat) : Nat × Nat :=
  let k := n.log2
  let lo := k*mantissa 2 1+mantissa n (2^k)
  (lo,lo+100*(k+1))
def least : Array Nat := Id.run do
  let mut a := Array.replicate (X+1) 0
  for p in [2:2001] do
    if a[p]! == 0 then
      let mut n := p*p
      while n ≤ X do
        if a[n]! == 0 then a := a.set! n p
        n := n+p
  return a
def table (j : Nat) (pf : Array Nat) : Nat × Nat × Nat := Id.run do
  let mut weights := (Array.replicate (X+1) 0).set! 1 D
  let mut G := D
  let mut I := 0
  let mut L := 0
  let mut gap := 0
  let mut gapOld := 0
  for n in [2:X+1] do
    let f := pf[n]!
    let p := if f == 0 then n else f
    let rho := if p == j then 2 else if p % j == 1 then j else 1
    if n == p then
      let (lo,hi) := logs n
      gap := max gap (399*hi-200*L)
      gapOld := max gapOld (398*hi-200*L)
      L := L+rho*lo/p
    let m := n/p
    let w := if m % p == 0 then 0 else rho*weights[m]!/(p-rho)
    weights := weights.set! n w
    let r := 2*n-1
    I := I+2*G/r
    if n ≤ 5000 then
      for i in [1:6] do
        let l := 2*i+1
        I := I+2*G/(l*r^l)
    G := G+w
  let hi := (logs X).2
  return (max gap (399*hi+2*D-200*L),max gapOld (398*hi+4*D-200*L),I)

end OPNTable


namespace OPNTable

/-- Independent validation of the factor table: generate the primality
flags by marking every multiple of every integer from 2 to sqrt(X). -/
def factorTableOK (pf : Array Nat) : Bool := Id.run do
  let mut composite := Array.replicate (X+1) false
  for p in [2:2001] do
    let mut n := p*p
    while n ≤ X do
      composite := composite.set! n true
      n := n+p
  for n in [2:X+1] do
    let f := pf[n]!
    let p := if f == 0 then n else f
    if p < 2 || n < p || n % p != 0 || composite[p]! then return false
  return true

end OPNTable
