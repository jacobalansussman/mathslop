import BroadInduction

namespace NewBounds

structure Trace where
  grid : Array Nat
  bounds : Array (Array Nat)
  integrals : Array (Array Nat)
  losses : Array (Nat × Nat)
  deriving Inhabited

def traceMixed (g : Nat) : Except String Trace := do
  let modes := #[1,3,5]
  let mut trace : Trace := ⟨#[g], #[#[0],#[0],#[0]], #[#[0],#[0],#[0]], #[]⟩
  while trace.grid.back! < 10^7*U do
    let a := trace.grid.back!
    let z := up (104*a) 100
    let v2 := z-4*U
    unless a < z && v2 < 2*a do throw "grid causality"
    let l3 ← penalty 3 v2 g trace.grid trace.bounds[1]!
    let l5 ← penalty 5 v2 g trace.grid trace.bounds[2]!
    unless l3 < D && l5 < D do throw "loss denominator"
    let mut fs := trace.integrals
    let mut sums := trace.bounds
    for i in [0:3] do
      let m := modes[i]!
      let shift := if m == 1 then 0 else if m == 3 then 1099 else 1610
      let mut fi := fs[i]!.back!
      let mut endpt := 0
      for j in js do
        if m != j then
          let h := 2*b j-4*U-shift
          let loss := if j == 3 then l3 else l5
          let C := k j*aFactor*rat D/rat (max 1 (m-1)*(D-loss))
          let area := power (a+h)+1-power (z+h)
          fi := fi + ceil (C*rat area*200/199)
          endpt := endpt+ceil (C*rat (power (z+h)+1)*rat U/rat (z+h))
      fs := fs.set! i (fs[i]!.push fi)
      let row := sums[i]!
      sums := sums.set! i (row.push (max row.back! (fi+endpt+ceil (rat D*(eps+err)))))
    trace := ⟨trace.grid.push z, sums,fs,trace.losses.push (l3,l5)⟩
  return trace

def finalCheck (T : Trace) : Bool :=
  let tail := ceil (17*aFactor*(k 3+k 5)*rat (power T.grid.back!+1)*200/199)
  T.grid.size == 312 && T.grid.back! == 10017473684 &&
  T.integrals[0]!.back!+tail+ceil (rat D*(eps+err))-correction 50500 == 691762950193299

def goodPower (x : Nat) : Bool :=
  let y := power x
  decide (y^200*x^199 ≤ D^200*U^199 ∧ D^200*U^199 < (y+1)^200*x^199)

def broadMode (i : Nat) : Nat := if i=0 then 1 else if i=1 then 3 else 5
def broadShift (i : Nat) : Nat := if i=0 then 0 else if i=1 then 1099 else 1610
def broadH (j i : Nat) : Nat := 2*b j-4*U-broadShift i

def stepArea (T : Trace) (j i n : Nat) : Nat :=
  let h := broadH j i
  power (T.grid[n]!+h)+1-power (T.grid[n+1]!+h)

def stepLoss (T : Trace) (j n : Nat) : Nat :=
  if j=3 then T.losses[n]!.1 else T.losses[n]!.2

def stepCoeff (T : Trace) (j i n : Nat) : Rat :=
  k j*aFactor*rat D/rat (max 1 (broadMode i-1)*(D-stepLoss T j n))

def integralPart (T : Trace) (j i n : Nat) : Nat :=
  if broadMode i = j then 0 else ceil (stepCoeff T j i n*rat (stepArea T j i n)*200/199)

def endpointPart (T : Trace) (j i n : Nat) : Nat :=
  let z := T.grid[n+1]!+broadH j i
  if broadMode i = j then 0 else ceil (stepCoeff T j i n*rat (power z+1)*rat U/rat z)

def prefixOK (T : Trace) (n : Nat) : Bool :=
  let z := T.grid[n+1]!
  let grid := T.grid.extract 0 (n+1)
  let row3 := T.bounds[1]!.extract 0 (n+1)
  let row5 := T.bounds[2]!.extract 0 (n+1)
  (match penalty 3 (z-4*U) 50500 grid row3, penalty 5 (z-4*U) 50500 grid row5 with
    | .ok a, .ok b => T.losses[n]! == (a,b) && a < D && b < D
    | _, _ => false) &&
  (List.range 3).all (fun i =>
    let int := T.integrals[i]!
    let s := T.bounds[i]!
    let k := int[n]!+integralPart T 3 i n+integralPart T 5 i n
    let e := endpointPart T 3 i n+endpointPart T 5 i n
    int[n+1]! == k && s[n+1]! == max s[n]! (k+e+ceil (rat D*(eps+err))) &&
    goodPower (T.grid[n]!+broadH 3 i) && goodPower (T.grid[n+1]!+broadH 3 i) &&
    goodPower (T.grid[n]!+broadH 5 i) && goodPower (T.grid[n+1]!+broadH 5 i)) &&
  z == up (104*T.grid[n]!) 100 && T.grid[n]! < z && z-4*U < 2*T.grid[n]!

def computedTrace : Trace :=
  match traceMixed 50500 with | .ok t => t | .error _ => default

def traceOK : Bool :=
  let T := computedTrace
  finalCheck T && T.grid[0]! == 50500 &&
  (List.range 3).all (fun i => (T.bounds[i]!)[0]! == 0 && (T.integrals[i]!)[0]! == 0) &&
  (List.range 311).all (prefixOK T)

theorem checked_trace : traceOK = true := by native_decide

#print axioms checked_trace
end NewBounds
