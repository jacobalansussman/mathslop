import DenCertData
import DenCertFinite
import DenCertBounds
import DenCertComposition
import DenCertLTE
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
open scoped BigOperators
namespace DenCert

def support : Finset ℕ := (rows.map (·.p)).toFinset
def weightNum (p : ℕ) : ℕ := ((rows.find? (fun r => r.p == p)).map (·.w)).getD 1000
def weight (p : ℕ) : ℚ := (weightNum p : ℚ)/1000
def evenMax (p : ℕ) : ℚ := ((rows.find? (fun r => r.p == p)).map (·.evenMax)).getD 1
def oddMax (p : ℕ) : ℚ := ((rows.find? (fun r => r.p == p)).map (·.oddMax)).getD 1
def multiplier : ℚ := (rows.map (fun r => oddMax r.p/evenMax r.p)).foldl max 1

def modelV (e : OrdEntry) (a : ℕ) : ℕ :=
  if e.d ∣ a+1 then e.c + val e.q (a+1) else 0
def modelZ (r : Row) (a : ℕ) : ℕ :=
  (r.orders.map (fun e => e.q^modelV e a)).prod
def modelB (r : Row) (a : ℕ) : ℚ :=
  (r.orders.map (fun e => weight e.q ^ modelV e a)).prod
def modelT (r : Row) (a : ℕ) : ℚ :=
  (r.p:ℚ)^(a-1)*modelB r a/weight r.p^a
def caseMax (r : Row) (a : ℕ) : ℚ :=
  if a%2=0 then evenMax r.p else oddMax r.p

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem semantic_table :
    (rows.map (·.p)).Nodup ∧
    ∀ r ∈ rows,
      r.p.Prime ∧ Odd r.p ∧ 2*(r.p:ℚ) ≤ weight r.p ∧
      weight r.p ≤ (r.p:ℚ)^3 ∧
      evenMax r.p = r.evenMax ∧ oddMax r.p = r.oddMax ∧
      1 ≤ evenMax r.p ∧ 1 ≤ oddMax r.p ∧
      (r.orders.map (·.q)).Nodup ∧
      (r.orders.map (·.q)).toFinset = support.erase r.p := by native_decide

theorem semantic_product_bound :
    1 ≤ multiplier ∧
    (∀ p ∈ support, oddMax p ≤ evenMax p * multiplier) ∧
    (∏ p ∈ support, evenMax p)*multiplier ≤ 10^16 := by native_decide

theorem semantic_finite :
    ∀ r ∈ rows, ∀ a ∈ (List.range r.cutoff).drop 1,
      admissible r.p a = true →
      modelZ r a ^ 3 ≤ r.p*2^a ∨ modelT r a ≤ caseMax r a := by native_decide

#print axioms semantic_finite
end DenCert

