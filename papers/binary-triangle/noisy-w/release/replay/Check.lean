import Std
/- Executable replication of both finite maxima. Unbounded Int arithmetic.
This program is not imported by Solution.lean. Running it is a computational
check, not a proof term certifying the result of the run. -/

namespace WReplay

def read (bs : ByteArray) (p n : Nat) (signed : Bool := false) : Int := Id.run do
  let mut acc : Nat := 0
  for i in [:n] do acc := acc + (bs[p+i]!.toNat <<< (8*i))
  if signed && (acc >>> (8*n-1)) > 0 then
    return (Int.ofNat acc) - (Int.ofNat (1 <<< (8*n)))
  return Int.ofNat acc

def center (data : ByteArray) (sz start m : Nat) (a b : Int) : Array Int := Id.run do
  let mut arr := Array.mkEmpty sz
  for i in [:sz/m] do
    let mut sum : Int := 0
    for j in [:m] do
      let e := read data (start + 8*(m*i+j)) 8 true
      let n := if m == 2 then 4 * (3*b + if j == 0 then a else -a)
               else 3*(b-a) + (if j == 1 || j == 2 || j == 4 then 8*a else 0)
      sum := sum + n*e
      arr := arr.push e
    for j in [:m] do
      let k := m*i+j
      let v := 24*b*arr[k]! - sum
      arr := arr.set! k v
  return arr

def blocks (data : ByteArray) : IO (Array (Array Int)) := do
  let mut tabs : Array (Array Int) := Array.replicate 32768 #[]
  let mut pos := 8+8*(32768+131072)
  let mut count := 0
  let mut rows := 0
  for _ in [:32769] do
    if pos+4 > data.size then throw <| IO.userError "truncated header"
    let r := (read data pos 2).toNat
    let c := data[pos+2]!.toNat
    let d := data[pos+3]!.toNat
    pos := pos+4
    if r == 65535 then
      unless c == 0 && d == 0 && pos == data.size && count == 756 && rows == 48287 do
        throw <| IO.userError "unexpected shape"
      return tabs
    unless r < 512 && c < 64 && d > 0 && d ≤ 64 && pos+256*d ≤ data.size do
      throw <| IO.userError "bad block header"
    unless tabs[64*r+c]!.isEmpty do throw <| IO.userError "duplicate block"
    let mut f : Array Int := Array.mkEmpty (64*d)
    for k in [:64*d] do f := f.push (read data (pos+4*k) 4 true)
    pos := pos + 256*d
    let mut mat := Array.mkEmpty 4096
    for i in [:64] do
      for j in [:64] do
        let mut z : Int := 0
        for k in [:d] do z := z + f[64*k+i]! * f[64*k+j]!
        mat := mat.push z
    tabs := tabs.set! (64*r+c) mat
    count := count+1
    rows := rows+d
  throw <| IO.userError "missing terminator"

def permutations : Array (Array Nat) :=
  #[#[0,1,2], #[0,2,1], #[1,0,2], #[1,2,0], #[2,0,1], #[2,1,0]]

def actions : Array (Array Nat) := Id.run do
  let mut maps := Array.mkEmpty 1296
  for p in permutations do
    for x in permutations do
      for y in permutations do
        for z in permutations do
          let s := #[x,y,z]
          let mut bits := Array.mkEmpty 27
          for ij in #[(0,1),(0,2),(1,2)] do
            let (l,r) := ij
            for i in [:3] do
              for j in [:3] do
                let a := p[l]!
                let b := p[r]!
                let u := s[l]![i]!
                let v := s[r]![j]!
                let dest := 9*(a+b-1) + (if a < b then 3*u+v else 3*v+u)
                bits := bits.push (1 <<< dest)
          let mut table := Array.mkEmpty 1536
          for k in [:3] do
            for t in [:512] do
              let mut out := 0
              for e in [:9] do
                if t.testBit e then out := out + bits[9*k+e]!
              table := table.push out
          maps := maps.push table
  return maps

def small (x : Nat) : Nat := ((x >>> 4) &&& 3) + ((x >>> 5) &&& 12)

def columns : Array Nat := Id.run do
  let mut out := Array.mkEmpty 512
  for a in [:512] do
    let mut v := 0
    for i in [:3] do
      for j in [:3] do
        if a.testBit (3*i+j) then v := v + (1 <<< (6*(2-j)+i))
    out := out.push v
  return out

def check (bs : ByteArray) (gs : Array (Array Int)) (a b expect : Int) : IO Unit := do
  let tri := center bs 32768 8 8 a b
  let one := center bs 131072 (8+8*32768) 2 a b
  let maps := actions
  let cols := columns
  let sub := (Array.range 512).map small
  let mut seen := ByteArray.mk (Array.replicate (1 <<< 27) 0)
  let mut biggest : Int := -(2^125)
  let mut witness := 0
  let mut total := 0
  for w in [:(1 <<< 27)] do
    if seen[w]! == 1 then continue
    total := total+1
    let x := w &&& 511
    let y := 512 + ((w >>> 9) &&& 511)
    let z := 1024 + (w >>> 18)
    let mut lin : Int := 0
    let mut gram : Int := 0
    for tab in maps do
      let t := tab[x]! + tab[y]! + tab[z]!
      seen := seen.set! t 1
      let r := t &&& 511
      let h := (t >>> 9) &&& 511
      let k := t >>> 18
      let u := sub[r]! + 16*sub[h]! + 256*sub[k]!
      let v := sub[r]! + 16*(h >>> 3) + 1024*(k >>> 3)
      lin := lin + tri[8*u+(r%2)+2*(h%2)+4*(k%2)]! + one[2*v+r%2]!
      let code := cols[h]! + 8*cols[k]!
      let mat := gs[64*r+(code >>> 12)]!
      if !mat.isEmpty then gram := gram + mat[code &&& 4095]!
    let score := lin + 576*b*gram
    if score > biggest then
      biggest := score
      witness := w
  IO.println s!"{a}/{b} cases={total} group={maps.size} max={biggest} word={witness}"
  unless maps.size == 1296 && total == 123744 && biggest == expect && biggest < 0 do
    throw <| IO.userError "unexpected maximum or coverage"
end WReplay

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "pass W.bin"
  let bs ← IO.FS.readBinFile file
  unless bs.size == 13675228 && WReplay.read bs 0 4 == 1233 && WReplay.read bs 4 4 == 2000 do
    throw <| IO.userError "wrong file"
  let gs ← WReplay.blocks bs
  WReplay.check bs gs 1233 2000 (-212262800457744)
  WReplay.check bs gs 3082467 5000000 (-4683547964560752)
