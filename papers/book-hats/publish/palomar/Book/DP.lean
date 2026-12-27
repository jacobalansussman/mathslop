/-! A numerical checker for a finite projection lower bound. This file
uses Lean's core library only, so that it can be compiled separately. -/
namespace Book.DP

@[inline] def atN (A : Array Nat) (i : Nat) := A.getD i 100000000

def row (old : Array Nat) (b c n : Nat) : Array Nat :=
  n.fold (fun i _ a =>
    let t := i+1
    let x := atN old t
    a.push (if b ≤ t then min x (atN a (t-b) + c) else x)) #[0]

def validate (g a : Array Nat) (b n : Nat) : Bool :=
  (n+1-b).fold (fun i _ ok =>
    ok && decide (atN g (i+b) ≤ b + atN a (i+b))) true

def run (f g : Array Nat) (n l : Nat) : Array Nat × Bool :=
  l.fold (fun i _ s =>
    let b := i+1
    let a := row s.1 b (atN f b) n
    (a, s.2 && validate g a b n)) (#[0],true)

def test (f g : Array Nat) (n : Nat) := (run f g n n).2

end Book.DP
