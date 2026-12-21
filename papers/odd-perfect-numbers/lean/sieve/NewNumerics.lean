import Lean
import Init.Data.Rat

namespace NewBounds

def D : Nat := 10^15
def U : Nat := 1000
def js : List Nat := [3,5]
def b (j : Nat) : Nat := if j == 3 then 3283 else 3520
def k (j : Nat) : Rat := if j == 3 then 128175/10000 else 21715/1000
def aFactor : Rat := 1018316/1000000
def eps : Rat := 1/1000
def err : Rat := 1/100000000
def up (a b : Nat) : Nat := (a+b-1)/b
def rat (n : Nat) : Rat := n
def ceil (x : Rat) : Nat := x.ceil.toNat
def power (x : Nat) : Nat := Id.run do
  let target := D^200 * U^199
  let fac := x^199
  let mut lo := 0
  let mut hi := D+1
  while lo+1 < hi do
    let mid := (lo+hi)/2
    if mid^200 * fac ≤ target then lo := mid else hi := mid
  return lo

def correction (g : Nat) : Nat := Id.run do
  let mut s : Rat := 0
  for j in js do
    let t := g+2*b j-3*U
    s := s + (99999/100000 : Rat)*k j*rat (power t)*rat U/rat t
  return s.floor.toNat

def bounded (g : Nat) (e : Rat) : Nat := Id.run do
  let mut s : Rat := 0
  for j in js do
    let h := 2*b j-4*U
    let l := rat (j-1)*((10001/10000 : Rat)*e + 1/10^15)
    let area := fun y => k j*aFactor*rat (power (y+h)+1)*200/199
    s := s + area g + area (2*g+4*U)*l/(1-l)
  return ceil s + ceil (rat D*(e+err)) - correction g

def penalty (j v2 g : Nat) (grid mass : Array Nat) : Except String Nat := do
  if v2 < 2*g then return 0
  let den := v2+2*b j
  let mut total := 0
  for i in [0:grid.size-1] do
    let l := grid[i]!
    if 2*l > v2 then break
    let u := den-2*l+8*U
    unless 0 < u && u < den && mass[i]! ≤ mass[i+1]! do
      throw "loss domain or monotonicity"
    total := total + (mass[i+1]! - mass[i]!) * u * (den+199*u)
  return up (1005*(j-1)*total) (1000*200*den*den)

def mixed (g : Nat) : Except String (Nat × Nat × Nat × Nat × Nat) := do
  let modes := #[1,3,5]
  let mut fs := #[0,0,0]
  let mut sums := #[#[0],#[0],#[0]]
  let mut p3 := 0
  let mut p5 := 0
  let mut grid := #[g]
  while grid.back! < 10^7*U do
    let a := grid.back!
    let z := up (104*a) 100
    let v2 := z-4*U
    unless a < z && v2 < 2*a do throw "grid causality"
    let l3 ← penalty 3 v2 g grid sums[1]!
    let l5 ← penalty 5 v2 g grid sums[2]!
    unless l3 < D && l5 < D do throw "loss denominator"
    p3 := max p3 l3
    p5 := max p5 l5
    for i in [0:3] do
      let m := modes[i]!
      let shift := if m == 1 then 0 else if m == 3 then 1099 else 1610
      let mut fi := fs[i]!
      let mut endpt := 0
      for j in js do
        if m != j then
          let h := 2*b j-4*U-shift
          let loss := if j == 3 then l3 else l5
          let C := k j*aFactor*rat D/rat (max 1 (m-1)*(D-loss))
          let area := power (a+h)+1-power (z+h)
          fi := fi + ceil (C*rat area*200/199)
          endpt := endpt+ceil (C*rat (power (z+h)+1)*rat U/rat (z+h))
      fs := fs.set! i fi
      let row := sums[i]!
      sums := sums.set! i (row.push (max row.back! (fi+endpt+ceil (rat D*(eps+err)))))
    grid := grid.push z
  let tail := ceil (17*aFactor*(k 3+k 5)*rat (power grid.back!+1)*200/199)
  let final := fs[0]!+tail+ceil (rat D*(eps+err))-correction g
  return (final, grid.size-1, grid.back!, p3, p5)

end NewBounds

open NewBounds in
def main : IO Unit := do
  let a := bounded 48200 0
  let b := bounded 48350 eps
  let (c,n,x,p3,p5) ← IO.ofExcept (mixed 50500)
  IO.println s!"fixed-point bounds (scale {D}): {a}, {b}, {c}"
  IO.println s!"grid: {n} intervals, final x*1000 = {x}; max scaled losses {p3}, {p5}"
  unless a < 69314*D/100000 && b < 69314*D/100000 && c < 693*D/1000 do
    throw (IO.userError "numerical contradiction failed")

