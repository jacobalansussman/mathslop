import OverlapCertEnd
open scoped BigOperators
namespace OverlapCert

def SupportOK (c : Cert) : Prop :=
  support c=(Finset.range (c.L+1)).filter (fun p => p.Prime ∧ Odd p)

theorem support_of_bound {c : Cert} (hsup : SupportOK c)
    {m : ℕ} (hodd : Odd m) (hbound : ∀ p ∈ m.primeFactors,p ≤ c.L) :
    m.primeFactors ⊆ support c := by
  intro p hp
  rw [hsup]
  simp only [Finset.mem_filter,Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (hbound p hp),Nat.prime_of_mem_primeFactors hp,
    hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩

theorem prime_dvd_product {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
    p ∣ ∏ q ∈ S,f q ↔ ∃ q ∈ S,p ∣ f q := by
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert q S hq ih => simp [hq,hp.dvd_mul,ih]

def part (P : ℕ → Prop) [DecidablePred P] (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter P,p^m.factorization p
def lowPart (L m : ℕ) : ℕ := part (fun p => p ≤ L) m
def highPart (L m : ℕ) : ℕ := part (fun p => ¬p ≤ L) m

theorem part_pos (P : ℕ → Prop) [DecidablePred P] (m : ℕ) : 0 < part P m := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

theorem prime_of_part {P : ℕ → Prop} [DecidablePred P] {m p : ℕ}
    (hp : p.Prime) (hd : p ∣ part P m) : p ∈ m.primeFactors ∧ P p := by
  obtain ⟨q,hq,hdq⟩ := (prime_dvd_product hp _ _).mp hd
  have hq' := Finset.mem_filter.mp hq
  have hqp := Nat.prime_of_mem_primeFactors hq'.1
  have hd' := hp.dvd_of_dvd_pow hdq
  have he : p=q := ((Nat.dvd_prime hqp).mp hd').resolve_left hp.ne_one
  simpa [he] using hq'

theorem part_mul (L : ℕ) {m : ℕ} (hm : m ≠ 0) :
    lowPart L m*highPart L m=m := by
  unfold lowPart highPart part
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hm).symm

theorem part_coprime (L m : ℕ) : (lowPart L m).Coprime (highPart L m) := by
  apply (Nat.disjoint_primeFactors (part_pos (fun p => p≤L) m).ne'
    (part_pos (fun p => ¬p≤L) m).ne').mp
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hlow := prime_of_part (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hhigh := prime_of_part (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  exact hhigh.2 hlow.2

theorem lowPart_bound (L m : ℕ) : ∀ p ∈ (lowPart L m).primeFactors,p≤L := by
  intro p hp
  exact (prime_of_part (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).2

theorem lowPart_odd (L : ℕ) {m : ℕ} (hm : m ≠ 0) (ho : Odd m) : Odd (lowPart L m) := by
  exact ho.of_dvd_nat ⟨highPart L m,(part_mul L hm).symm⟩

theorem shared_cutoff_gcd (L : ℕ) {m : ℕ} (hm : m ≠ 0)
    (hcommon : ∀ p ∈ (Nat.gcd m (ArithmeticFunction.sigma 1 m)).primeFactors,p≤L) :
    Nat.gcd (highPart L m) (ArithmeticFunction.sigma 1 m)=1 := by
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro p hp hd
  have hpt : p ∣ highPart L m := dvd_trans hd (Nat.gcd_dvd_left _ _)
  have hpm : p ∣ m := by
    rw [←part_mul L hm]
    exact dvd_mul_of_dvd_right hpt _
  have hps : p ∣ ArithmeticFunction.sigma 1 m := dvd_trans hd (Nat.gcd_dvd_right _ _)
  have hg0 : Nat.gcd m (ArithmeticFunction.sigma 1 m) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hm)).ne'
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_gcd hpm hps,hg0⟩
  exact (prime_of_part hp hpt).2 (hcommon p hmem)

theorem test4_m {c : Cert} (hc : TableOK c) (hk : CanonicalOK c)
    (hf : FiniteOK c) (hsup : SupportOK c) (hB : c.B=4)
    (hrows : c.rows.all (rowCheck c.B c.h)=true)
    {m : ℕ} (hm : m ≠ 0) (ho : Odd m)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m) (hI : I m<2)
    (k : ℕ)
    (htest : (Nat.gcd (highPart c.L m) (ArithmeticFunction.sigma 1 m):ℚ)^3 ≤
      (k:ℚ)*(R (highPart c.L m):ℚ))
    (hnum : c.C*k ≤ 10^16) :
    m ≤ 10^16*R m*(D m)^3 := by
  have he := part_mul c.L hm
  have hS := support_of_bound hsup (lowPart_odd c.L hm ho) (lowPart_bound c.L m)
  have hh := split_test4 (s:=lowPart c.L m) (T:=highPart c.L m) hc hk hf hB hrows
    (part_pos (fun p => p≤c.L) m).ne' (part_pos (fun p => ¬p≤c.L) m).ne'
    (part_coprime c.L m) hS (by rwa [he]) (by rwa [he]) k (by rwa [he]) hnum
  simpa only [he] using hh

theorem test5_m {c : Cert} (hc : TableOK c) (hk : CanonicalOK c)
    (hf : FiniteOK c) (hsup : SupportOK c) (hB : c.B=5)
    (hrows : c.rows.all (rowCheck c.B c.h)=true)
    {m : ℕ} (hm : m ≠ 0) (ho : Odd m)
    (hfour : ¬4 ∣ ArithmeticFunction.sigma 1 m) (hI : I m<2)
    (k : ℕ)
    (htest : (Nat.gcd (highPart c.L m) (ArithmeticFunction.sigma 1 m):ℚ)^6*
      (highPart c.L m:ℚ) ≤ (k:ℚ)*(R (highPart c.L m):ℚ)^2)
    (hnum : c.C^2*k ≤ 10^32) :
    m ≤ 10^16*R m*(D m)^3 := by
  have he := part_mul c.L hm
  have hS := support_of_bound hsup (lowPart_odd c.L hm ho) (lowPart_bound c.L m)
  have hh := split_test5 (s:=lowPart c.L m) (T:=highPart c.L m) hc hk hf hB hrows
    (part_pos (fun p => p≤c.L) m).ne' (part_pos (fun p => ¬p≤c.L) m).ne'
    (part_coprime c.L m) hS (by rwa [he]) (by rwa [he]) k (by rwa [he]) hnum
  simpa only [he] using hh

theorem highPart_eq_one (L m : ℕ) (hbound : ∀ p ∈ m.primeFactors,p≤L) :
    highPart L m=1 := by
  unfold highPart part
  apply Finset.prod_eq_one
  intro p hp
  have hh := Finset.mem_filter.mp hp
  exact False.elim (hh.2 (hbound p hh.1))

#print axioms test4_m
#print axioms test5_m
#print axioms part_mul
#print axioms part_coprime
#print axioms shared_cutoff_gcd
end OverlapCert
