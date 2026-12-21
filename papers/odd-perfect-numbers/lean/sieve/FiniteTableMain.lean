import FiniteTable

open OPNTable in
def main : IO Unit := do
  let p := least
  for (j,b,J) in [(3,3283,64638),(5,3520,39637)] do
    let (h,o,i) := table j p
    IO.println s!"j={j} deficit*200D={h}; old deficit*200D={o}; integral*D={i}"
    unless h ≤ 200*D*b/1000 && i ≥ D*J/100 do
      throw (IO.userError s!"certificate failed for j={j}")

