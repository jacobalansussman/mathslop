import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace OPN
theorem normalized_geom_le (p : ℝ) (hp : 1 < p) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), p^k) / p^n ≤ p/(p-1) := by
  have hpp : 0 < p := by linarith
  have hn : 0 < p^n := pow_pos hpp _
  have hm : 0 < p-1 := by linarith
  apply (div_le_div_iff₀ hn hm).2
  rw [geom_sum_mul, pow_succ]
  nlinarith

end OPN


open ArithmeticFunction
namespace OddPerfectABC

def g (p a : ℕ) : ℕ := ∑ i ∈ Finset.range (a+1), p^i

lemma g_pos (p a : ℕ) : 0 < g p a := by
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩

lemma g_gt {p a : ℕ} (hp : 0 < p) (ha : 0 < a) : p^a < g p a := by
  cases a with
  | zero => omega
  | succ a =>
    unfold g
    rw [Finset.sum_range_succ]
    exact Nat.lt_add_of_pos_left (g_pos p a)

lemma g_geom (p a : ℕ) : (p:ℤ)^ (a+1) - 1 = ((p:ℤ)-1)*(g p a:ℤ) := by
  simpa [g,mul_comm] using (geom_sum_mul (p:ℤ) (a+1)).symm

lemma g_le_two_mul {p a : ℕ} (hp : 2 ≤ p) : g p a ≤ 2*p^a := by
  have h1 : (1:ℝ)<(p:ℝ) := by exact_mod_cast (show 1<p by omega)
  have h2 : (p:ℝ)/(p-1) ≤ 2 := by
    rw [div_le_iff₀ (sub_pos.mpr h1)]
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have h3 := (OPN.normalized_geom_le (p:ℝ) h1 a).trans h2
  have h4 := (div_le_iff₀ (pow_pos (by linarith : (0:ℝ)<p) a)).mp h3
  exact_mod_cast h4

lemma g_coprime {p a : ℕ} (hp : p.Prime) : p.Coprime (g p a) := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have hz : (g p a : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have ho : (g p a : ZMod p)=1 := by
    simp only [g,Nat.cast_sum,Nat.cast_pow,ZMod.natCast_self]
    rw [Finset.sum_range_succ']
    simp [zero_pow]
  letI : Fact p.Prime := ⟨hp⟩
  exact zero_ne_one (hz.symm.trans ho)

lemma g_mod_two {p a : ℕ} (hp : ¬ 2 ∣ p) : (g p a : ZMod 2) = (a+1:ℕ) := by
  have h1 : (p : ZMod 2)=1 := by
    have hh : p%2=1 := by omega
    have hh' : ((p%2:ℕ):ZMod 2)=(p:ZMod 2) := ZMod.natCast_mod _ _
    rw [hh] at hh'
    exact hh'.symm
  simp [g,h1]

lemma component_sigma_split {p a A : ℕ} (hp : p.Prime) (hpA : p.Coprime A) :
    sigma 1 (p^a*A)=g p a * sigma 1 A := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hpA.pow_left _),sigma_apply_prime_pow hp]
  simp [g]

lemma component_sigma_dvd {p a A : ℕ} (hp : p.Prime) (hpA : p.Coprime A)
    (hperf : sigma 1 (p^a*A)=2*(p^a*A)) : g p a ∣ 2*A := by
  apply ((g_coprime (a:=a) hp).symm.pow_right a).dvd_of_dvd_mul_left
  refine ⟨sigma 1 A,?_⟩
  rw [← component_sigma_split hp hpA,hperf]
  ring

lemma component_power_bound {p a A : ℕ} (hp : p.Prime) (hpA : p.Coprime A)
    (hA : 0 < A) (hperf : sigma 1 (p^a*A)=2*(p^a*A)) :
    (p^a)^2 ≤ 2*(p^a*A) := by
  obtain ha | ha := Nat.eq_zero_or_pos a
  · subst a
    simp
    omega
  · have hg := g_gt hp.pos ha
    have hh := Nat.le_of_dvd (by positivity : 0<2*A) (component_sigma_dvd hp hpA hperf)
    calc
      (p^a)^2 = p^a * p^a := by ring
      _ ≤ p^a * (2*A) := Nat.mul_le_mul_left _ (hg.le.trans hh)
      _ = 2*(p^a*A) := by ring

end OddPerfectABC
open ArithmeticFunction
namespace OddPerfectABC

lemma split_component {N P : ℕ} (hN : N ≠ 0) (hP : P.Prime) :
    ∃ A, 0<A ∧ P.Coprime A ∧ N=P^N.factorization P*A := by
  let A := N / P^N.factorization P
  have hd : P^N.factorization P ∣ N := (hP.pow_dvd_iff_le_factorization hN).2 le_rfl
  have he : N=P^N.factorization P*A := (Nat.mul_div_cancel' hd).symm
  have hA : A ≠ 0 := by
    intro h
    apply hN
    rw [he,h,mul_zero]
  refine ⟨A,Nat.pos_of_ne_zero hA,hP.coprime_iff_not_dvd.mpr ?_,he⟩
  intro h
  have hv := congrArg (fun n : ℕ => n.factorization P) he
  rw [Nat.factorization_mul (pow_ne_zero _ hP.ne_zero) hA, Finsupp.add_apply,
      Nat.factorization_pow_self hP] at hv
  have := hP.factorization_pos_of_dvd hA h
  omega

lemma prod_eq_sigma (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, g p (n.factorization p) = sigma 1 n := by
  simpa [g] using (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) hn).symm

lemma dvd_supplier {A P : ℕ} (hA : A ≠ 0) (hP : P.Prime) (h : P ∣ sigma 1 A) :
    ∃ p∈A.primeFactors, P ∣ g p (A.factorization p) := by
  rw [← prod_eq_sigma A hA] at h
  classical
  generalize A.primeFactors = S at h ⊢
  induction S using Finset.induction_on with
  | empty => simp [hP.not_dvd_one] at h
  | insert p S hp ih =>
    rw [Finset.prod_insert hp, hP.dvd_mul] at h
    rcases h with h | h
    · exact ⟨p,Finset.mem_insert_self _ _,h⟩
    · obtain ⟨r,hr,hh⟩ := ih h
      exact ⟨r,Finset.mem_insert_of_mem hr,hh⟩

lemma not_two_dvd_g_of_even {p a : ℕ} (hp : ¬2∣p) (ha : Even a) : ¬2∣g p a := by
  intro hd
  have hz : (g p a : ZMod 2)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [g_mod_two hp] at hz
  have hdiv := (ZMod.natCast_eq_zero_iff (a+1) 2).mp hz
  obtain ⟨k,hk⟩ := ha
  omega

lemma even_of_not_two_dvd_g {p a : ℕ} (hp : ¬2∣p) (hg : ¬2∣g p a) : Even a := by
  have h : ¬ 2 ∣ (a+1) := by
    intro hd
    apply hg
    apply (ZMod.natCast_eq_zero_iff (g p a) 2).mp
    rw [g_mod_two hp]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  exact ⟨a/2, by omega⟩

lemma square_of_odd_sigma {A : ℕ} (hA : A ≠ 0) (hodd : ¬2∣A)
    (hsig : ¬2∣sigma 1 A) : IsSquare A := by
  rw [Nat.isSquare_iff_even_factorization]
  intro p hp
  by_cases hpd : p∣A
  · have hmem : p∈A.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpd,hA⟩
    have hgod : ¬2∣g p (A.factorization p) := by
      intro hh
      apply hsig
      rw [← prod_eq_sigma A hA]
      exact hh.trans (Finset.dvd_prod_of_mem (fun p => g p (A.factorization p)) hmem)
    exact even_of_not_two_dvd_g (fun h => hodd (h.trans hpd)) hgod
  · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
    exact ⟨0, rfl⟩

lemma sigma_strict_ratio {B T : ℕ} (hB : 0<B) (hT : 1<T) (hperf : sigma 1 (B*T)=2*(B*T)) :
    sigma 1 B + 1 ≤ 2*B := by
  have hBT : 0<B*T := by positivity
  have hproper : B < B*T := by nlinarith
  have hemb : ∀ x∈B.divisors, x*T∈(B*T).divisors.erase 1 := by
    intro x hx
    have hd := (Nat.mem_divisors.mp hx).1
    have hx0 : 0<x := Nat.pos_of_dvd_of_pos hd hB
    apply Finset.mem_erase.mpr
    exact ⟨by nlinarith, Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right hd T,by omega⟩⟩
  have hh : (∑ x∈B.divisors, x*T) ≤ ∑ y∈(B*T).divisors.erase 1,y := by
    have h1 : (∑ x∈B.divisors, x*T) = ∑ y∈B.divisors.image (·*T),y := by
      rw [Finset.sum_image]
      intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_right (by omega) h
    rw [h1]
    apply Finset.sum_le_sum_of_subset
    intro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    exact hemb x hx
  rw [← Finset.sum_mul, ← sigma_one_apply] at hh
  have h1 : 1 ∈ (B*T).divisors := Nat.one_mem_divisors.mpr (by omega)
  have he := Finset.sum_erase_add ((B*T).divisors) (fun x => x) h1
  rw [← sigma_one_apply,hperf] at he
  apply Nat.succ_le_iff.mpr
  by_contra! hneg
  nlinarith only [Nat.mul_le_mul_right T hneg,he,hh]

end OddPerfectABC
open ArithmeticFunction
namespace OddPerfectABC

structure Reduction (N P p a A d t b e D : ℕ) : Prop where
  primeP : P.Prime
  primep : p.Prime
  pltP : p < P
  aEven : Even a
  apos : 0 < a
  oddp : ¬2∣p
  oddA : ¬2∣A
  coprimePA : P.Coprime A
  coprimeA : p.Coprime A
  sqA : IsSquare A
  Apos : 0<A
  dpos : 0<d
  epos : 0<e
  Dpos : 0<D
  pNotDvdE : ¬p∣e
  prodN : N=P*p^a*A
  supplier : g p a=d*P
  expSplit : a=b+t
  dLower : p^t ≤ 2*d
  defD : (p-1)*d=1+p^t*D
  sigA : sigma 1 A=e*p^b
  highEq : 2*(p-1)*A=e*(p^(b+1)+D)
  prodEq : 2*A*p^t=d*e*(P+1)

lemma ppart {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ∃ e, 0<e ∧ (¬p∣e) ∧ n=p^n.factorization p*e := by
  obtain ⟨e,hpos,hc,he⟩ := split_component hn hp
  exact ⟨e,hpos,hp.coprime_iff_not_dvd.mp hc,he⟩

lemma factorization_two_at {p : ℕ} (hp : p.Prime) (h : p ≠ 2) :
    (2:ℕ).factorization p = 0 := by
  exact Nat.factorization_eq_zero_of_not_dvd (fun hd => h ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one))

lemma factorization_eval_mul {p x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x*y).factorization p=x.factorization p+y.factorization p := by
  rw [Nat.factorization_mul hx hy,add_apply]

lemma q_relation {p P d a : ℕ} (hp : 1<p) (hsig : g p a=d*P) :
    p^(a+1) = (p-1)*d*P +1 := by
  have h := g_geom p a
  rw [hsig] at h
  have h' : ((p:ℤ)^(a+1))=(((p-1:ℕ):ℤ)*(d:ℤ)*(P:ℤ))+1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,Nat.cast_mul] at *
    linarith only [h]
  exact_mod_cast h'

lemma q_def {p P d a t u : ℕ} (hp : 2<p) (hd : 0<d)
    (ht : t≤a) (hu : P+1=p^t*u) (hq : p^(a+1) = (p-1)*d*P+1) :
    ∃ D, 0<D ∧ (p-1)*d=1+p^t*D := by
  let q := (p-1)*d
  have hpow : p^(a+1)=p^t*p^(a+1-t) := by rw [← pow_add, show t+(a+1-t)=a+1 by omega]
  have he : p^t*(q*u) = p^t*p^(a+1-t)+(q-1) := by
    change p^(a+1)=q*P+1 at hq
    have hq1 : 1<q := by dsimp [q]; exact lt_of_lt_of_le (by omega : 1<p-1) (by simpa using Nat.mul_le_mul_left (p-1) (show 1≤d by omega))
    nlinarith only [congrArg (q * ·) hu,hpow,hq,Nat.sub_add_cancel hq1.le]
  have hh : p^t∣q-1 := by
    refine (Nat.dvd_add_iff_right (dvd_mul_right (p^t) (p^(a+1-t)))).mpr ?_
    rw [← he]
    exact dvd_mul_right _ _
  obtain ⟨D,hD⟩ := hh
  have hq1 : 1<q := by dsimp [q]; exact lt_of_lt_of_le (by omega : 1<p-1) (by simpa using Nat.mul_le_mul_left (p-1) (show 1≤d by omega))
  exact ⟨D,by by_contra! hh; simp [show D=0 by omega] at hD; omega,by omega⟩

lemma d_lower {p d t D : ℕ} (hp : 2<p) (hd : 0<d)
    (hD : (p-1)*d=1+p^t*D) : p^t≤2*d := by
  cases t with
  | zero => simp; omega
  | succ t =>
    let y := p^(t+1)
    let s := g p t
    have hy : 0<y := by dsimp [y]; positivity
    have hs : 0<s := g_pos _ _
    have hs' : (p-1)*s=y-1 := by
      have hh := g_geom p t
      have hpos : 1≤y := by omega
      change (y:ℤ)-1=((p:ℤ)-1)*(s:ℤ) at hh
      have hc : (((p-1)*s:ℕ):ℤ)=((y-1:ℕ):ℤ) := by
        rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤p), Nat.cast_sub hpos]
        simpa using hh.symm
      exact_mod_cast hc
    have hsum : (p-1)*(d+s)=y*(D+1) := by
      change (p-1)*d=1+y*D at hD
      nlinarith only [hD,hs',Nat.sub_add_cancel (show 1≤y by omega)]
    have hpprime : (p-1).Coprime p := by
      have hh : Nat.gcd p (p-1)=Nat.gcd ((p-1)+1) (p-1) := by rw [Nat.sub_add_cancel (by omega : 1≤p)]
      simpa [Nat.Coprime,Nat.gcd_comm,Nat.gcd_add_self_left] using hh
    have hh : y∣d+s := (hpprime.pow_right (t+1)).symm.dvd_of_dvd_mul_left ⟨D+1,hsum⟩
    have hle := Nat.le_of_dvd (by omega : 0<d+s) hh
    have hhalf : 2*s ≤ y := by nlinarith only [hs', Nat.sub_add_cancel (show 1≤y by omega), show 2≤p-1 by omega]
    omega

theorem reduce_one {N P : ℕ} (hN : N≠0) (hP : P.Prime)
    (hodd : ¬2∣N) (hperf : sigma 1 N=2*N)
    (hmax : ∀ p∈N.primeFactors, p≤P) (h1 : N.factorization P=1) :
    ∃ p a A d t b e D, Reduction N P p a A d t b e D := by
  obtain ⟨M,hM,hPc,hNM⟩ := split_component hN hP
  rw [h1,pow_one] at hNM
  have hMP : ¬P∣M := hP.coprime_iff_not_dvd.mp hPc
  have hPo : ¬2∣P := fun hh => hodd (hh.trans (hNM ▸ dvd_mul_right P M))
  have hMperf : (P+1)*sigma 1 M=2*(P*M) := by
    rw [hNM, ← pow_one P, component_sigma_split hP hPc, show g P 1=P+1 by simp [g,Finset.sum_range_succ,add_comm]] at hperf
    simpa using hperf
  have hPsd : P∣sigma 1 M := by
    have hpd : P∣(P+1)*sigma 1 M := by rw [hMperf]; exact ⟨2*M,by ring⟩
    exact (hP.coprime_iff_not_dvd.mpr (by simpa using hP.not_dvd_one)).dvd_of_dvd_mul_left hpd
  obtain ⟨p,hpM,hPs⟩ := dvd_supplier hM.ne' hP hPsd
  have hp := Nat.prime_of_mem_primeFactors hpM
  have hpD := (Nat.mem_primeFactors.mp hpM).2.1
  have hpN : p∣N := hpD.trans (hNM ▸ dvd_mul_left M P)
  have hpmax := hmax p (Nat.mem_primeFactors.mpr ⟨hp,hpN,hN⟩)
  have hpne : p≠P := fun h => hMP (h ▸ hpD)
  have hplt : p<P := lt_of_le_of_ne hpmax hpne
  have hpo : ¬2∣p := fun hh => hodd (hh.trans hpN)
  have hpge : 2<p := by
    have hp2 := hp.two_le
    by_contra! h
    have he : p=2 := by omega
    exact hpo (by rw [he])
  let a := M.factorization p
  have ha : 0<a := hp.factorization_pos_of_dvd hM.ne' hpD
  obtain ⟨A,hA,hpc,hMA⟩ := split_component hM.ne' hp
  change M=p^a*A at hMA
  obtain ⟨d,hd⟩ := hPs
  change g p a=P*d at hd
  rw [mul_comm P] at hd
  have hdpos : 0<d := by have hh := g_pos p a; rw [hd] at hh; exact Nat.pos_of_mul_pos_right hh
  have hAo : ¬2∣A := fun hh => hodd (hh.trans (show A∣N by rw [hNM,hMA]; exact (dvd_mul_left A (p^a)).trans (dvd_mul_left _ _)))
  have hpowpos : 0<p^a := pow_pos hp.pos _
  have hbalance : (P+1)*(d*P*sigma 1 A)=2*(P*(p^a*A)) := by
    rwa [hMA,component_sigma_split hp hpc,hd] at hMperf
  have hcancel : (P+1)*d*sigma 1 A=2*p^a*A := by
    apply Nat.eq_of_mul_eq_mul_left hP.pos
    convert hbalance using 1 <;> ring
  have hAsigodd : ¬2∣sigma 1 A := by
    have h2P : 2∣P+1 := by omega
    intro h2A
    have h4 := Nat.mul_dvd_mul h2P h2A
    have h' : 4∣2*(p^a*A) := by
      have h44 : 4∣((P+1)*sigma 1 A)*d := h4.trans (dvd_mul_right _ _)
      rw [show ((P+1)*sigma 1 A)*d=(P+1)*d*sigma 1 A by ring,hcancel] at h44
      simpa [mul_assoc] using h44
    have hh : 2 ∣ p^a*A := by omega
    rw [← hMA] at hh
    exact hodd (hh.trans (hNM ▸ dvd_mul_left M P))
  have hAe := square_of_odd_sigma hA.ne' hAo hAsigodd
  have hdeodd : ¬2∣d := by
    have h2P : 2∣P+1 := by omega
    intro h2d
    have h4 : 4∣(P+1)*d := Nat.mul_dvd_mul h2P h2d
    have h' : 4∣2*(p^a*A) := by
      have hh := h4.trans (dvd_mul_right ((P+1)*d) (sigma 1 A))
      convert hh using 1 <;> nlinarith only [hcancel]
    have hh : 2 ∣ p^a*A := by omega
    rw [← hMA] at hh
    exact hodd (hh.trans (hNM ▸ dvd_mul_left M P))
  have haEven : Even a := even_of_not_two_dvd_g hpo (fun h => by
    rw [hd,Nat.prime_two.dvd_mul] at h
    exact h.elim hdeodd hPo)
  have hpd : ¬p∣d := by
    intro h
    exact (hp.coprime_iff_not_dvd.mp (g_coprime (a:=a) hp)) (hd ▸ h.trans (dvd_mul_right d P))
  let t := (P+1).factorization p
  let b := (sigma 1 A).factorization p
  obtain ⟨e,he,hpe,heq⟩ := ppart hp (sigma_pos 1 A hA.ne').ne'
  change sigma 1 A=p^b*e at heq
  obtain ⟨u,hu,_,huq⟩ := ppart hp (show P+1≠0 by omega)
  change P+1=p^t*u at huq
  have hFt : ((P+1)*d*sigma 1 A).factorization p=t+b := by
    rw [factorization_eval_mul (by positivity) (sigma_pos 1 A hA.ne').ne',
        factorization_eval_mul (by positivity) hdpos.ne', Nat.factorization_eq_zero_of_not_dvd hpd,add_zero]
  have hFa : (2*p^a*A).factorization p=a := by
    rw [factorization_eval_mul (by positivity) hA.ne',
        factorization_eval_mul (by decide) hpowpos.ne', factorization_two_at hp (by omega),
        Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hpc), zero_add,add_zero]
  have hab : a=b+t := by rw [hcancel,hFa] at hFt; omega
  have hb1 : 2*A*p^t=d*e*(P+1) := by
    have h := hcancel
    rw [heq,hab,pow_add] at h
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos b)
    convert h.symm using 1 <;> ring
  have hq := q_relation (by omega : 1<p) hd
  obtain ⟨D,hD,hDeq⟩ := q_def hpge hdpos (by omega : t≤a) huq hq
  have hhigh : 2*(p-1)*A=e*(p^(b+1)+D) := by
    have hq' : (p-1)*d*(P+1)=p^(a+1)+p^t*D := by nlinarith only [hq,hDeq]
    have hpw : p^(a+1)=p^t*p^(b+1) := by rw [← pow_add,show a+1=t+(b+1) by omega]
    rw [hpw] at hq'
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos t)
    calc
      p^t * (2*(p-1)*A) = (p-1)*(2*A*p^t) := by ring
      _ = e*((p-1)*d*(P+1)) := by rw [hb1]; ring
      _ = p^t*(e*(p^(b+1)+D)) := by rw [hq']; ring
  exact ⟨p,a,A,d,t,b,e,D,hP,hp,hplt,haEven,ha,hpo,hAo,hPc.of_dvd_right (by rw [hMA]; exact dvd_mul_left _ _),hpc,hAe,hA,hdpos,he,hD,hpe,
    by rw [hNM,hMA]; ring,hd,hab,d_lower hpge hdpos hDeq,hDeq,by rw [heq,mul_comm],hhigh,hb1⟩

end OddPerfectABC
namespace OddPerfectABC

def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

def ABC101 (K : ℝ) : Prop :=
  ∀ x y : ℕ, 0<x → 0<y → x.Coprime y →
    ((x+y:ℕ):ℝ) ≤ K * (radical (x*y*(x+y)):ℝ)^((101:ℝ)/100)

lemma rad_pos (n : ℕ) : 0<radical n := by
  unfold radical
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

lemma rad_dvd (n : ℕ) (hn : n ≠ 0) : radical n ∣ n := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have h := (Nat.mem_primeFactors.mp hp)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (h.1.factorization_pos_of_dvd hn h.2.1).ne'
  rw [hk,pow_succ]
  exact dvd_mul_left _ _

lemma rad_le {n : ℕ} (hn : 0<n) : radical n ≤ n := Nat.le_of_dvd hn (rad_dvd n hn.ne')

lemma rad_dvd_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m∣n) :
    radical m ∣ radical n :=
  Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (Nat.primeFactors_mono h hn)

lemma rad_mul_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    radical (m*n) ≤ radical m*radical n := by
  unfold radical
  rw [Nat.primeFactors_mul hm hn]
  have h := Finset.prod_union_inter (s₁:=m.primeFactors) (s₂:=n.primeFactors) (f:=fun p=>p)
  rw [← h]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos ?_)
  exact fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos

lemma rad_sq_le {A : ℕ} (hA : 0<A) (h : IsSquare A) : radical A ^ 2 ≤ A := by
  obtain ⟨a,rfl⟩ := h
  rw [← pow_two] at hA ⊢ 
  have ha : 0<a := by
    by_contra! hzero
    have hz : a=0 := by omega
    simp [hz] at hA
  simpa [radical,Nat.primeFactors_pow _ (by decide : (2:ℕ)≠0)] using
    (Nat.pow_le_pow_left (rad_le ha) 2)

lemma rad_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : radical (p^k)=p := by
  simp [radical,Nat.primeFactors_pow p hk,hp.primeFactors]

lemma rad_core {N P p a A d t b e D : ℕ} (h : Reduction N P p a A d t b e D) :
    (radical (p^(b+1)*D*(p^(b+1)+D)):ℝ) ≤ 2*(p:ℝ)^3*d/(p:ℝ)^t*(radical A:ℝ) := by
  have hpw : 0<p^(b+1) := pow_pos h.primep.pos _
  have hs : 0<p^(b+1)+D := by omega
  have hp : (0:ℝ)<p := by exact_mod_cast h.primep.pos
  have hd : (0:ℝ)<d := by exact_mod_cast h.dpos
  have h01 := rad_mul_le (mul_pos hpw h.Dpos).ne' hs.ne'
  have h02 := rad_mul_le hpw.ne' h.Dpos.ne'
  rw [rad_prime_pow h.primep (by omega : b+1≠0)] at h02
  have hD : radical D ≤ D := rad_le h.Dpos
  have hp1 : 0<p-1 := by have := h.primep.one_lt; omega
  have hden : 0<2*(p-1)*A := Nat.mul_pos (Nat.mul_pos (by decide) hp1) h.Apos
  have hdsum : p^(b+1)+D ∣ 2*(p-1)*A := ⟨e, by rw [h.highEq]; ring⟩
  have hS := Nat.le_of_dvd (rad_pos _) (rad_dvd_of_dvd hden.ne' hdsum)
  have hp1' : 0<2*(p-1) := Nat.mul_pos (by decide) hp1
  have h03 := rad_mul_le hp1'.ne' h.Apos.ne'
  have h2n : 2*(p-1) ≤ 2*p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hS' := hS.trans (h03.trans (Nat.mul_le_mul_right _ ((rad_le hp1').trans h2n)))
  have hR := h01.trans (Nat.mul_le_mul (h02.trans (Nat.mul_le_mul_left _ hD)) hS')
  have hnD : p^t*D ≤ p*d := by
    have hh := Nat.mul_le_mul_right d (Nat.sub_le p 1)
    have hh' := h.defD
    omega
  apply le_trans (show (radical (p^(b+1)*D*(p^(b+1)+D)):ℝ) ≤ (p:ℝ)*D*(2*p*radical A) by exact_mod_cast hR)
  have hcD : (p:ℝ)^t*(D:ℝ) ≤ (p:ℝ)*d := by exact_mod_cast hnD
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hp _)]
  have hx := mul_le_mul_of_nonneg_right hcD (show 0≤2*(p:ℝ)^2*(radical A:ℝ) by positivity)
  nlinarith only [hx]

lemma coprime_core {N P p a A d t b e D : ℕ} (h : Reduction N P p a A d t b e D) :
    (p^(b+1)).Coprime D := by
  apply Nat.Coprime.pow_left
  apply h.primep.coprime_iff_not_dvd.mpr
  intro hd
  have hs : p∣p^(b+1)+D := dvd_add (by rw [pow_succ]; exact dvd_mul_left _ _) hd
  have heq : p∣2*(p-1)*A := by rw [h.highEq]; exact hs.trans (dvd_mul_left _ _)
  rw [h.primep.dvd_mul,h.primep.dvd_mul] at heq
  rcases heq with (h2|hm)|hA
  · have hp2 := h.primep.two_le
    have hh := Nat.le_of_dvd (by decide : 0<2) h2
    have ht : p=2 := by omega
    exact h.oddp (by rw [ht])
  · have hl := h.primep.one_lt
    have hh := Nat.le_of_dvd (by omega : 0<p-1) hm
    omega
  · exact (h.primep.coprime_iff_not_dvd.mp h.coprimeA) hA

lemma A_upper {N P p a A d t b e D : ℕ} (h : Reduction N P p a A d t b e D) :
    (A:ℝ) ≤ 2*(e:ℝ)*(p:ℝ)^b := by
  have hP := h.primeP.one_lt
  have hp := h.primep.two_le
  have he : (0:ℝ)<e := by exact_mod_cast h.epos
  have hp' : (0:ℝ)<p := by exact_mod_cast h.primep.pos
  have hl : (P:ℝ)+1≤2*(P:ℝ) := by exact_mod_cast (show P+1≤2*P by omega)
  have hsig := g_le_two_mul (a:=a) hp
  rw [h.supplier] at hsig
  have hh : (d:ℝ)*P ≤ 2*(p:ℝ)^a := by exact_mod_cast hsig
  have hb : (2:ℝ)*A*(p:ℝ)^t = (d:ℝ)*e*(P+1) := by exact_mod_cast h.prodEq
  have hm := mul_le_mul_of_nonneg_left hl (show 0≤(d:ℝ)*e by positivity)
  have hn := mul_le_mul_of_nonneg_right hh (show 0≤2*(e:ℝ) by positivity)
  rw [h.expSplit,pow_add] at hn
  apply le_of_mul_le_mul_right _ (pow_pos hp' t)
  nlinarith only [hb,hm,hn]

lemma log_radA {N P p a A d t b e D : ℕ} (h : Reduction N P p a A d t b e D) :
    2*Real.log (radical A:ℝ) ≤ Real.log 2 + Real.log e + (b:ℝ)*Real.log p := by
  have hl : (radical A:ℝ)^2 ≤ 2*(e:ℝ)*(p:ℝ)^b :=
    (show (radical A:ℝ)^2 ≤ A by exact_mod_cast rad_sq_le h.Apos h.sqA).trans (A_upper h)
  have hlog := Real.log_le_log (by exact_mod_cast pow_pos (rad_pos A) 2) hl
  have hp : (0:ℝ)<p := by exact_mod_cast h.primep.pos
  have he : (0:ℝ)<e := by exact_mod_cast h.epos
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_mul two_ne_zero he.ne',
      Real.log_pow] at hlog
  norm_num at hlog
  exact hlog

lemma high_log {N P p a A d t b e D : ℕ} (h : Reduction N P p a A d t b e D)
    {K : ℝ} (hK : 0<K) (habc : ABC101 K) (ha : 6≤a) :
    (a:ℝ)/4*Real.log p ≤
      2*Real.log d+Real.log e-(t:ℝ)*Real.log p +
       (200:ℝ)/101*Real.log K+3*Real.log 2 := by
  have hp : (0:ℝ)<p := by exact_mod_cast h.primep.pos
  have hd : (0:ℝ)<d := by exact_mod_cast h.dpos
  have he : (0:ℝ)<e := by exact_mod_cast h.epos
  have hr : (0:ℝ)<radical A := by exact_mod_cast rad_pos A
  have hpw : 0<p^(b+1) := pow_pos h.primep.pos _
  have hcast : (0:ℝ)<(p:ℝ)^(b+1) := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) (rad_core h) (by norm_num : (0:ℝ)≤101/100)
  have hab := habc _ _ hpw h.Dpos (coprime_core h)
  have hle : (p:ℝ)^(b+1) ≤ K*(2*(p:ℝ)^3*d/(p:ℝ)^t*(radical A:ℝ))^((101:ℝ)/100) := by
    apply le_trans _ (hab.trans (mul_le_mul_of_nonneg_left hrpow hK.le))
    exact_mod_cast (Nat.le_add_right (p^(b+1)) D)
  have hlog := Real.log_le_log hcast hle
  rw [Real.log_mul hK.ne' (by positivity), Real.log_rpow (by positivity),
      Real.log_mul (by positivity) hr.ne', Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) hd.ne', Real.log_mul two_ne_zero (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow] at hlog
  push_cast at hlog
  norm_num at hlog
  have hlogA := log_radA h
  have hap : (6:ℝ)≤a := by exact_mod_cast ha
  have hbt : (a:ℝ)=(b:ℝ)+(t:ℝ) := by exact_mod_cast h.expSplit
  have ht : (0:ℝ)≤t := by positivity
  have hineq : (a:ℝ)/4 ≤ (a:ℝ)-4-2*((b:ℝ)+1)/101 := by linarith
  have hplog : 0≤Real.log p := Real.log_nonneg (by exact_mod_cast h.primep.one_lt.le)
  have hf := mul_le_mul_of_nonneg_right hineq hplog
  nlinarith only [hlog,hlogA,hf,congrArg (fun x : ℝ => x * Real.log p) hbt]

end OddPerfectABC
namespace OddPerfectABC


theorem cert21 {x y d : ℤ} (hy : 2≤y) (hd : 1≤d) :
    ∃ U V R : ℤ, U*(x*y + 1)+V*(d + x^2 + x + 1)=R ∧ 0<R ∧ R≤128*y^2*d^1 := by
  refine ⟨(-x*y - y + 1),(y^2),(d*y^2 + y^2 - y + 1),by ring, ?_, ?_⟩
  · let Y := y-2
    let Z := d-1
    have hY : 0≤Y := by dsimp [Y]; omega
    have hZ : 0≤Z := by dsimp [Z]; omega
    have hh : (d*y^2 + y^2 - y + 1) = 1+(Y^2*Z + 2*Y^2 + 4*Y*Z + 7*Y + 4*Z + 6) := by dsimp [Y,Z]; ring
    rw [hh]
    have hn : 0≤(Y^2*Z + 2*Y^2 + 4*Y*Z + 7*Y + 4*Z + 6) := by positivity
    omega
  · let Y := y-2
    let Z := d-1
    have hY : 0≤Y := by dsimp [Y]; omega
    have hZ : 0≤Z := by dsimp [Z]; omega
    have hh : 128*y^2*d^1 - (d*y^2 + y^2 - y + 1) = (127*Y^2*Z + 126*Y^2 + 508*Y*Z + 505*Y + 508*Z + 505) := by dsimp [Y,Z]; ring
    have hn : 0≤(127*Y^2*Z + 126*Y^2 + 508*Y*Z + 505*Y + 508*Z + 505) := by positivity
    omega


theorem cert22 {x y d : ℤ} (hy : 2≤y) (hd : 1≤d) :
    ∃ U V R : ℤ, U*(x^2*y + 1)+V*(d + x^2 + x + 1)=R ∧ 0<R ∧ R≤128*y^2*d^2 := by
  refine ⟨(-d*y + x*y + 1),(d*y^2 - x*y^2 + y^2 - y),(d^2*y^2 + 2*d*y^2 - 2*d*y + y^2 - y + 1),by ring, ?_, ?_⟩
  · let Y := y-2
    let Z := d-1
    have hY : 0≤Y := by dsimp [Y]; omega
    have hZ : 0≤Z := by dsimp [Z]; omega
    have hh : (d^2*y^2 + 2*d*y^2 - 2*d*y + y^2 - y + 1) = 1+(Y^2*Z^2 + 4*Y^2*Z + 4*Y^2 + 4*Y*Z^2 + 14*Y*Z + 13*Y + 4*Z^2 + 12*Z + 10) := by dsimp [Y,Z]; ring
    rw [hh]
    have hn : 0≤(Y^2*Z^2 + 4*Y^2*Z + 4*Y^2 + 4*Y*Z^2 + 14*Y*Z + 13*Y + 4*Z^2 + 12*Z + 10) := by positivity
    omega
  · let Y := y-2
    let Z := d-1
    have hY : 0≤Y := by dsimp [Y]; omega
    have hZ : 0≤Z := by dsimp [Z]; omega
    have hh : 128*y^2*d^2 - (d^2*y^2 + 2*d*y^2 - 2*d*y + y^2 - y + 1) = (127*Y^2*Z^2 + 252*Y^2*Z + 124*Y^2 + 508*Y*Z^2 + 1010*Y*Z + 499*Y + 508*Z^2 + 1012*Z + 501) := by dsimp [Y,Z]; ring
    have hn : 0≤(127*Y^2*Z^2 + 252*Y^2*Z + 124*Y^2 + 508*Y*Z^2 + 1010*Y*Z + 499*Y + 508*Z^2 + 1012*Z + 501) := by positivity
    omega


theorem cert41 {x y d : ℤ} (hy : 2≤y) (hd : 1≤d) :
    ∃ U V R : ℤ, U*(x*y + 1)+V*(d + x^4 + x^3 + x^2 + x + 1)=R ∧ 0<R ∧ R≤128*y^4*d^1 := by
  refine ⟨(-x^3*y^3 - x^2*y^3 + x^2*y^2 - x*y^3 + x*y^2 - x*y - y^3 + y^2 - y + 1),(y^4),(d*y^4 + y^4 - y^3 + y^2 - y + 1),by ring, ?_, ?_⟩
  · let Y := y-2
    let Z := d-1
    have hY : 0≤Y := by dsimp [Y]; omega
    have hZ : 0≤Z := by dsimp [Z]; omega
    have hh : (d*y^4 + y^4 - y^3 + y^2 - y + 1) = 1+(Y^4*Z + 2*Y^4 + 8*Y^3*Z + 15*Y^3 + 24*Y^2*Z + 43*Y^2 + 32*Y*Z + 55*Y + 16*Z + 26) := by dsimp [Y,Z]; ring
    rw [hh]
    have hn : 0≤(Y^4*Z + 2*Y^4 + 8*Y^3*Z + 15*Y^3 + 24*Y^2*Z + 43*Y^2 + 32*Y*Z + 55*Y + 16*Z + 26) := by positivity
    omega
  · let Y := y-2
    let Z := d-1
    have hY : 0≤Y := by dsimp [Y]; omega
    have hZ : 0≤Z := by dsimp [Z]; omega
    have hh : 128*y^4*d^1 - (d*y^4 + y^4 - y^3 + y^2 - y + 1) = (127*Y^4*Z + 126*Y^4 + 1016*Y^3*Z + 1009*Y^3 + 3048*Y^2*Z + 3029*Y^2 + 4064*Y*Z + 4041*Y + 2032*Z + 2021) := by dsimp [Y,Z]; ring
    have hn : 0≤(127*Y^4*Z + 126*Y^4 + 1016*Y^3*Z + 1009*Y^3 + 3048*Y^2*Z + 3029*Y^2 + 4064*Y*Z + 4041*Y + 2032*Z + 2021) := by positivity
    omega


theorem cert42 {x y d : ℤ} (hy : 2≤y) (hd : 1≤d) :
    ∃ U V R : ℤ, U*(x^2*y + 1)+V*(d + x^4 + x^3 + x^2 + x + 1)=R ∧ 0<R ∧ R≤128*y^4*d^2 := by
  refine ⟨(-d*x^2*y^3 - d*x*y^3 - d*y^3 + d*y^2 + x^3*y^3 - x^3*y^2 - x^2*y - x*y^2 - y + 1),(d*y^4 - x*y^4 + x*y^3 + y^4 - y^3 + y^2),(d^2*y^4 + 2*d*y^4 - 2*d*y^3 + 2*d*y^2 + y^4 - y^3 + y^2 - y + 1),by ring, ?_, ?_⟩
  · let Y := y-2
    let Z := d-1
    have hY : 0≤Y := by dsimp [Y]; omega
    have hZ : 0≤Z := by dsimp [Z]; omega
    have hh : (d^2*y^4 + 2*d*y^4 - 2*d*y^3 + 2*d*y^2 + y^4 - y^3 + y^2 - y + 1) = 1+(Y^4*Z^2 + 4*Y^4*Z + 4*Y^4 + 8*Y^3*Z^2 + 30*Y^3*Z + 29*Y^3 + 24*Y^2*Z^2 + 86*Y^2*Z + 81*Y^2 + 32*Y*Z^2 + 112*Y*Z + 103*Y + 16*Z^2 + 56*Z + 50) := by dsimp [Y,Z]; ring
    rw [hh]
    have hn : 0≤(Y^4*Z^2 + 4*Y^4*Z + 4*Y^4 + 8*Y^3*Z^2 + 30*Y^3*Z + 29*Y^3 + 24*Y^2*Z^2 + 86*Y^2*Z + 81*Y^2 + 32*Y*Z^2 + 112*Y*Z + 103*Y + 16*Z^2 + 56*Z + 50) := by positivity
    omega
  · let Y := y-2
    let Z := d-1
    have hY : 0≤Y := by dsimp [Y]; omega
    have hZ : 0≤Z := by dsimp [Z]; omega
    have hh : 128*y^4*d^2 - (d^2*y^4 + 2*d*y^4 - 2*d*y^3 + 2*d*y^2 + y^4 - y^3 + y^2 - y + 1) = (127*Y^4*Z^2 + 252*Y^4*Z + 124*Y^4 + 1016*Y^3*Z^2 + 2018*Y^3*Z + 995*Y^3 + 3048*Y^2*Z^2 + 6058*Y^2*Z + 2991*Y^2 + 4064*Y*Z^2 + 8080*Y*Z + 3993*Y + 2032*Z^2 + 4040*Z + 1997) := by dsimp [Y,Z]; ring
    have hn : 0≤(127*Y^4*Z^2 + 252*Y^4*Z + 124*Y^4 + 1016*Y^3*Z^2 + 2018*Y^3*Z + 995*Y^3 + 3048*Y^2*Z^2 + 6058*Y^2*Z + 2991*Y^2 + 4064*Y*Z^2 + 8080*Y*Z + 3993*Y + 2032*Z^2 + 4040*Z + 1997) := by positivity
    omega


theorem cert43 {x y d : ℤ} (hy : 2≤y) (hd : 1≤d) :
    ∃ U V R : ℤ, U*(x^3*y + 1)+V*(d + x^4 + x^3 + x^2 + x + 1)=R ∧ 0<R ∧ R≤128*y^4*d^3 := by
  refine ⟨(-d^2*x*y^3 - d^2*y^3 + d*x^3*y^3 + 2*d*x^2*y^3 - d*x^2*y^2 + d*x*y^2 + x^3*y^2 - x^3*y + x^2*y^3 + x*y^2 + y^2 - y + 1),(d^2*y^4 - d*x^2*y^4 - d*x*y^4 + d*x*y^3 + 2*d*y^4 - 2*d*y^3 - x^2*y^3 + x^2*y^2 - x*y^4 + x*y^3 - x*y^2 + y^4 - y^3),(d^3*y^4 + 3*d^2*y^4 - 3*d^2*y^3 + 3*d*y^4 - 3*d*y^3 + y^4 - y^3 + y^2 - y + 1),by ring, ?_, ?_⟩
  · let Y := y-2
    let Z := d-1
    have hY : 0≤Y := by dsimp [Y]; omega
    have hZ : 0≤Z := by dsimp [Z]; omega
    have hh : (d^3*y^4 + 3*d^2*y^4 - 3*d^2*y^3 + 3*d*y^4 - 3*d*y^3 + y^4 - y^3 + y^2 - y + 1) = 1+(Y^4*Z^3 + 6*Y^4*Z^2 + 12*Y^4*Z + 8*Y^4 + 8*Y^3*Z^3 + 45*Y^3*Z^2 + 87*Y^3*Z + 57*Y^3 + 24*Y^2*Z^3 + 126*Y^2*Z^2 + 234*Y^2*Z + 151*Y^2 + 32*Y*Z^3 + 156*Y*Z^2 + 276*Y*Z + 175*Y + 16*Z^3 + 72*Z^2 + 120*Z + 74) := by dsimp [Y,Z]; ring
    rw [hh]
    have hn : 0≤(Y^4*Z^3 + 6*Y^4*Z^2 + 12*Y^4*Z + 8*Y^4 + 8*Y^3*Z^3 + 45*Y^3*Z^2 + 87*Y^3*Z + 57*Y^3 + 24*Y^2*Z^3 + 126*Y^2*Z^2 + 234*Y^2*Z + 151*Y^2 + 32*Y*Z^3 + 156*Y*Z^2 + 276*Y*Z + 175*Y + 16*Z^3 + 72*Z^2 + 120*Z + 74) := by positivity
    omega
  · let Y := y-2
    let Z := d-1
    have hY : 0≤Y := by dsimp [Y]; omega
    have hZ : 0≤Z := by dsimp [Z]; omega
    have hh : 128*y^4*d^3 - (d^3*y^4 + 3*d^2*y^4 - 3*d^2*y^3 + 3*d*y^4 - 3*d*y^3 + y^4 - y^3 + y^2 - y + 1) = (127*Y^4*Z^3 + 378*Y^4*Z^2 + 372*Y^4*Z + 120*Y^4 + 1016*Y^3*Z^3 + 3027*Y^3*Z^2 + 2985*Y^3*Z + 967*Y^3 + 3048*Y^2*Z^3 + 9090*Y^2*Z^2 + 8982*Y^2*Z + 2921*Y^2 + 4064*Y*Z^3 + 12132*Y*Z^2 + 12012*Y*Z + 3921*Y + 2032*Z^3 + 6072*Z^2 + 6024*Z + 1973) := by dsimp [Y,Z]; ring
    have hn : 0≤(127*Y^4*Z^3 + 378*Y^4*Z^2 + 372*Y^4*Z + 120*Y^4 + 1016*Y^3*Z^3 + 3027*Y^3*Z^2 + 2985*Y^3*Z + 967*Y^3 + 3048*Y^2*Z^3 + 9090*Y^2*Z^2 + 8982*Y^2*Z + 2921*Y^2 + 4064*Y*Z^3 + 12132*Y*Z^2 + 12012*Y*Z + 3921*Y + 2032*Z^3 + 6072*Z^2 + 6024*Z + 1973) := by positivity
    omega


theorem cert44 {x y d : ℤ} (hy : 2≤y) (hd : 1≤d) :
    ∃ U V R : ℤ, U*(x^4*y + 1)+V*(d + x^4 + x^3 + x^2 + x + 1)=R ∧ 0<R ∧ R≤128*y^4*d^4 := by
  refine ⟨(-d^3*y^3 + d^2*x^3*y^3 + 2*d^2*x^2*y^3 + 3*d^2*x*y^3 + 3*d^2*y^2 - 2*d*x^3*y^2 + d*x^2*y^3 - 3*d*x^2*y^2 + 3*d*x*y^3 - 3*d*x*y^2 - 3*d*y + x^3*y - x^2*y^2 + x^2*y + x*y^3 - x*y^2 + x*y + 1),(d^3*y^4 - d^2*x^3*y^4 - d^2*x^2*y^4 - d^2*x*y^4 + 3*d^2*y^4 - 3*d^2*y^3 + 2*d*x^3*y^3 - d*x^2*y^4 + d*x^2*y^3 - 2*d*x*y^4 + 3*d*y^4 - 3*d*y^3 + 3*d*y^2 - x^3*y^2 + x^2*y^3 - x*y^4 + y^4 - y^3 + y^2 - y),(d^4*y^4 + 4*d^3*y^4 - 4*d^3*y^3 + 6*d^2*y^4 - 6*d^2*y^3 + 6*d^2*y^2 + 4*d*y^4 - 4*d*y^3 + 4*d*y^2 - 4*d*y + y^4 - y^3 + y^2 - y + 1),by ring, ?_, ?_⟩
  · let Y := y-2
    let Z := d-1
    have hY : 0≤Y := by dsimp [Y]; omega
    have hZ : 0≤Z := by dsimp [Z]; omega
    have hh : (d^4*y^4 + 4*d^3*y^4 - 4*d^3*y^3 + 6*d^2*y^4 - 6*d^2*y^3 + 6*d^2*y^2 + 4*d*y^4 - 4*d*y^3 + 4*d*y^2 - 4*d*y + y^4 - y^3 + y^2 - y + 1) = 1+(Y^4*Z^4 + 8*Y^4*Z^3 + 24*Y^4*Z^2 + 32*Y^4*Z + 16*Y^4 + 8*Y^3*Z^4 + 60*Y^3*Z^3 + 174*Y^3*Z^2 + 228*Y^3*Z + 113*Y^3 + 24*Y^2*Z^4 + 168*Y^2*Z^3 + 474*Y^2*Z^2 + 616*Y^2*Z + 305*Y^2 + 32*Y*Z^4 + 208*Y*Z^3 + 576*Y*Z^2 + 748*Y*Z + 371*Y + 16*Z^4 + 96*Z^3 + 264*Z^2 + 344*Z + 170) := by dsimp [Y,Z]; ring
    rw [hh]
    have hn : 0≤(Y^4*Z^4 + 8*Y^4*Z^3 + 24*Y^4*Z^2 + 32*Y^4*Z + 16*Y^4 + 8*Y^3*Z^4 + 60*Y^3*Z^3 + 174*Y^3*Z^2 + 228*Y^3*Z + 113*Y^3 + 24*Y^2*Z^4 + 168*Y^2*Z^3 + 474*Y^2*Z^2 + 616*Y^2*Z + 305*Y^2 + 32*Y*Z^4 + 208*Y*Z^3 + 576*Y*Z^2 + 748*Y*Z + 371*Y + 16*Z^4 + 96*Z^3 + 264*Z^2 + 344*Z + 170) := by positivity
    omega
  · let Y := y-2
    let Z := d-1
    have hY : 0≤Y := by dsimp [Y]; omega
    have hZ : 0≤Z := by dsimp [Z]; omega
    have hh : 128*y^4*d^4 - (d^4*y^4 + 4*d^3*y^4 - 4*d^3*y^3 + 6*d^2*y^4 - 6*d^2*y^3 + 6*d^2*y^2 + 4*d*y^4 - 4*d*y^3 + 4*d*y^2 - 4*d*y + y^4 - y^3 + y^2 - y + 1) = (127*Y^4*Z^4 + 504*Y^4*Z^3 + 744*Y^4*Z^2 + 480*Y^4*Z + 112*Y^4 + 1016*Y^3*Z^4 + 4036*Y^3*Z^3 + 5970*Y^3*Z^2 + 3868*Y^3*Z + 911*Y^3 + 3048*Y^2*Z^4 + 12120*Y^2*Z^3 + 17958*Y^2*Z^2 + 11672*Y^2*Z + 2767*Y^2 + 4064*Y*Z^4 + 16176*Y*Z^3 + 24000*Y*Z^2 + 15636*Y*Z + 3725*Y + 2032*Z^4 + 8096*Z^3 + 12024*Z^2 + 7848*Z + 1877) := by dsimp [Y,Z]; ring
    have hn : 0≤(127*Y^4*Z^4 + 504*Y^4*Z^3 + 744*Y^4*Z^2 + 480*Y^4*Z + 112*Y^4 + 1016*Y^3*Z^4 + 4036*Y^3*Z^3 + 5970*Y^3*Z^2 + 3868*Y^3*Z + 911*Y^3 + 3048*Y^2*Z^4 + 12120*Y^2*Z^3 + 17958*Y^2*Z^2 + 11672*Y^2*Z + 2767*Y^2 + 4064*Y*Z^4 + 16176*Y*Z^3 + 24000*Y*Z^2 + 15636*Y*Z + 3725*Y + 2032*Z^4 + 8096*Z^3 + 12024*Z^2 + 7848*Z + 1877) := by positivity
    omega

end OddPerfectABC
open ArithmeticFunction
namespace OddPerfectABC

lemma sigma_le_ratio {p a : ℕ} (hp : p.Prime) :
    (sigma 1 (p^a):ℝ) ≤ (p:ℝ)^a*(1+2/(p:ℝ)) := by
  have hR : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have h2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hh : (p:ℝ)/(p-1) ≤ 1+2/(p:ℝ) := by
    rw [div_le_iff₀ (sub_pos.mpr hR)]
    have hP : (0:ℝ)<p := by linarith
    field_simp
    nlinarith
  have he := (OPN.normalized_geom_le (p:ℝ) hR a).trans hh
  have he' := (div_le_iff₀ (pow_pos (by linarith : (0:ℝ)<p) a)).mp he
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  simpa [mul_comm] using he'

lemma prod_components_pos (A : ℕ) (S : Finset ℕ) :
    0 < ∏ q ∈ S, q^A.factorization q ∨ 0∈S := by
  by_cases hs : 0∈S
  · exact Or.inr hs
  · left
    exact Finset.prod_pos (fun q hq => pow_pos (Nat.pos_of_ne_zero (fun h => hs (h ▸ hq))) _)

lemma sigma_prod_components {A : ℕ} (S : Finset ℕ)
    (hS : ∀ q∈S, q.Prime) :
    sigma 1 (∏ q ∈ S, q^A.factorization q) = ∏ q ∈ S, g q (A.factorization q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    have hqp := hS q (Finset.mem_insert_self _ _)
    have hSp : ∀ x∈S, x.Prime := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert hq,Finset.prod_insert hq,← ih hSp]
    apply component_sigma_split hqp
    apply Nat.Coprime.prod_right
    intro r hr
    apply Nat.Coprime.pow_right
    exact hqp.coprime_iff_not_dvd.mpr (fun h => hq (((Nat.dvd_prime (hSp r hr)).mp h).resolve_left hqp.ne_one ▸ hr))

lemma product_prime_absent {A p : ℕ} (hp : p.Prime) (S : Finset ℕ) (hS : ∀ q∈S, ¬p∣g q (A.factorization q)) :
    ¬p∣∏ q∈S,g q (A.factorization q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | insert q S hq ih =>
    rw [Finset.prod_insert hq,hp.dvd_mul,not_or]
    exact ⟨hS q (Finset.mem_insert_self _ _), ih (fun r hr => hS r (Finset.mem_insert_of_mem hr))⟩

lemma prod_abundancy_le {A r : ℕ} (S : Finset ℕ)
    (hS : ∀ q∈S, q.Prime ∧ r≤q) (hr0 : 0<r) :
    (sigma 1 (∏ q∈S, q^A.factorization q):ℝ) ≤
      (∏ q∈S, (q:ℝ)^A.factorization q) * (1+2/(r:ℝ))^S.card := by
  rw [sigma_prod_components S (fun q hq => (hS q hq).1)]
  push_cast
  rw [← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro q hq
    positivity
  · intro q hq
    have hp := (hS q hq).1
    have hr : (0:ℝ)<r := by exact_mod_cast hr0
    have hl : (r:ℝ)≤q := by exact_mod_cast (hS q hq).2
    have hq : (0:ℝ)<q := by exact_mod_cast hp.pos
    have hf : (2:ℝ)/(q:ℝ) ≤ 2/(r:ℝ) := by
      apply (div_le_div_iff₀ hq hr).mpr
      linarith
    have he := sigma_le_ratio (a:=A.factorization q) hp
    rw [sigma_one_apply_prime_pow hp] at he
    simpa [g] using he.trans (mul_le_mul_of_nonneg_left (show 1+2/(q:ℝ)≤1+2/(r:ℝ) by linarith only [hf]) (by positivity))

lemma deficit_product {B : ℕ} {x y : ℝ} (hB : 0<B) (hxy : 0≤x ∧ x≤2 ∧ 0≤y ∧ y≤2)
    (hdef : sigma 1 B+1≤2*B)
    (hperf : (2:ℝ)*B ≤ (sigma 1 B:ℝ)*((1+x)^4*(1+y)^2)) :
    (1:ℝ) ≤ B*(1440*x+8*y) := by
  have hx0 := hxy.1
  have hy0 := hxy.2.2.1
  have hx2 : (1+x)^2≤9 := by nlinarith only [hxy.1,hxy.2.1,mul_nonneg (sub_nonneg.mpr hxy.2.1) (show 0≤x+4 by linarith [hxy.1])]
  have hy2 : (1+y)^2≤9 := by nlinarith only [hxy.2.2.1,hxy.2.2.2,mul_nonneg (sub_nonneg.mpr hxy.2.2.2) (show 0≤y+4 by linarith [hxy.2.2.1])]
  have hxx : (1+x)^2 - 1 ≤ 4*x := by nlinarith only [mul_nonneg hxy.1 (sub_nonneg.mpr hxy.2.1)]
  have hyy : (1+y)^2 - 1 ≤ 4*y := by nlinarith only [mul_nonneg hxy.2.2.1 (sub_nonneg.mpr hxy.2.2.2)]
  have hx4 : (1+x)^4-1 ≤ 40*x := by
    have h := mul_le_mul hxx (show (1+x)^2+1≤10 by linarith) (by positivity : 0≤(1+x)^2+1) (by positivity : 0≤4*x)
    nlinarith only [h]
  have ht := mul_le_mul hx4 hy2 (by positivity : 0≤(1+y)^2) (by positivity : 0≤40*x)
  have hR : (1+x)^4*(1+y)^2-1≤720*x+4*y := by nlinarith only [ht,hyy,hxy.1]
  have hD : (sigma 1 B:ℝ)+1≤2*B := by exact_mod_cast hdef
  have hM := mul_le_mul_of_nonneg_left hR (show 0≤(sigma 1 B:ℝ) by positivity)
  have hN := mul_le_mul_of_nonneg_right (show (sigma 1 B:ℝ)≤2*B by linarith) (show 0≤720*x+4*y by positivity)
  nlinarith only [hM,hN,hD,hperf]

end OddPerfectABC
namespace OddPerfectABC

lemma cert_all {x y d : ℤ} (hx0 : 0≤x) (hy : 2≤y) (hd : 1≤d) {a k : ℕ}
    (ha : a=2 ∨ a=4) (hk : 1≤k) (hk' : k≤a) :
    ∃ U V R : ℤ, U*(y*x^k+1)+V*((g x.natAbs a:ℤ)+d)=R ∧
    0<R ∧ R≤128*y^a*d^k := by
  have hx : (x.natAbs:ℤ)=x := Int.natAbs_of_nonneg hx0
  rcases ha with rfl | rfl
  · have hh : k=1 ∨ k=2 := by omega
    rcases hh with rfl | rfl
    · simpa [g,Finset.sum_range_succ,hx,add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm] using cert21 (x:=x) hy hd
    · simpa [g,Finset.sum_range_succ,hx,add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm] using cert22 (x:=x) hy hd
  · have hh : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases hh with rfl | rfl | rfl | rfl
    · simpa [g,Finset.sum_range_succ,hx,add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm] using cert41 (x:=x) hy hd
    · simpa [g,Finset.sum_range_succ,hx,add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm] using cert42 (x:=x) hy hd
    · simpa [g,Finset.sum_range_succ,hx,add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm] using cert43 (x:=x) hy hd
    · simpa [g,Finset.sum_range_succ,hx,add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm] using cert44 (x:=x) hy hd


end OddPerfectABC
open ArithmeticFunction
namespace OddPerfectABC

structure SmallSupplier (p a A e : ℕ) : Prop where
  witness : ∃ r v m k, r.Prime ∧ 0<v ∧ 0<m ∧ 1≤k ∧ k≤a ∧
    r^v ∣ A ∧ g r v=m*p^k ∧ r*m ≤ 5760*e

lemma suppliers {N P p a A d b e D : ℕ} (h : Reduction N P p a A d 0 b e D)
    (ha : a≤4) : p≤5760*e ∨ SmallSupplier p a A e := by
  classical
  let W := A.primeFactors.filter (fun q => p∣g q (A.factorization q))
  let V := A.primeFactors.filter (fun q => ¬p∣g q (A.factorization q))
  let B := ∏ q∈V, q^A.factorization q
  let C := ∏ q∈W, q^A.factorization q
  have hWp : ∀ q∈W,q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hVp : ∀ q∈V,q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hA : A=C*B := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization h.Apos.ne'
  have hC : 0<C := Finset.prod_pos (fun q hq => pow_pos (hWp q hq).pos _)
  have hB : 0<B := Finset.prod_pos (fun q hq => pow_pos (hVp q hq).pos _)
  have hSigC := sigma_prod_components (A:=A) W hWp
  have hSigB := sigma_prod_components (A:=A) V hVp
  have hSig : sigma 1 A=(sigma 1 C)*(sigma 1 B) := by
    rw [hSigC,hSigB,Finset.prod_filter_mul_prod_filter_not]
    exact (prod_eq_sigma A h.Apos.ne').symm
  have haeq : b=a := by have hh := h.expSplit; omega
  have hsp : sigma 1 A=e*p^a := by rw [h.sigA,haeq]
  have hpB : ¬p∣sigma 1 B := by
    rw [hSigB]
    exact product_prime_absent h.primep V (fun q hq => (Finset.mem_filter.mp hq).2)
  have hpA : p∣sigma 1 A := by
    rw [hsp]
    have hh : 0<a := h.apos
    obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    rw [hz,pow_succ]
    exact ⟨e*p^z,by ring⟩
  obtain ⟨r₀,hr₀,hr₀d⟩ := dvd_supplier h.Apos.ne' h.primep hpA
  have hWne : W.Nonempty := ⟨r₀,Finset.mem_filter.mpr ⟨hr₀,hr₀d⟩⟩
  obtain ⟨r,hr,hrmin⟩ := Finset.exists_min_image W id hWne
  have hrP := hWp r hr
  let v := A.factorization r
  have hvmem := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1).2.1
  have hv : 0<v := hrP.factorization_pos_of_dvd h.Apos.ne' hvmem
  have hrvd : r^v∣A := (hrP.pow_dvd_iff_le_factorization h.Apos.ne').mpr le_rfl
  let k := (g r v).factorization p
  obtain ⟨m,hm,hmp,hgm⟩ := ppart h.primep (g_pos r v).ne'
  change g r v=p^k*m at hgm
  have hk : 1≤k := h.primep.factorization_pos_of_dvd (g_pos r v).ne' (Finset.mem_filter.mp hr).2
  have hGd : g r v ∣ sigma 1 A := by
    rw [← prod_eq_sigma A h.Apos.ne']
    exact Finset.dvd_prod_of_mem (fun q => g q (A.factorization q)) (Finset.mem_filter.mp hr).1
  have hK : k≤a := by
    apply (h.primep.pow_dvd_iff_le_factorization (sigma_pos 1 A h.Apos.ne').ne').mp
      ((show p^k∣g r v by rw [hgm]; exact dvd_mul_right _ _).trans hGd) |>.trans
    rw [hsp,factorization_eval_mul h.epos.ne' (pow_ne_zero _ h.primep.ne_zero),
      Nat.factorization_eq_zero_of_not_dvd h.pNotDvdE,Nat.factorization_pow_self h.primep,zero_add]
  have hbmd : m*sigma 1 B∣e := by
    have hh : g r v ∣ sigma 1 C := by
      rw [hSigC]
      exact Finset.dvd_prod_of_mem (fun q => g q (A.factorization q)) hr
    have hh2 := Nat.mul_dvd_mul hh (dvd_refl (sigma 1 B))
    rw [← hSig,hsp,hgm] at hh2
    have hh3 : m*sigma 1 B∣p^a*e := by
      rw [mul_comm (p^a)]
      exact (dvd_mul_left (m*sigma 1 B) (p^k)).trans (by rwa [mul_assoc] at hh2)
    exact (((h.primep.coprime_iff_not_dvd.mpr hmp).mul_right
      (h.primep.coprime_iff_not_dvd.mpr hpB)).symm.pow_right a).dvd_of_dvd_mul_left hh3
  have hcard : W.card≤a := by
    have hh : p^W.card ∣ sigma 1 C := by
      rw [hSigC,← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      exact fun q hq => (Finset.mem_filter.mp hq).2
    have hh' : sigma 1 C∣sigma 1 A := by rw [hSig]; exact dvd_mul_right _ _
    have hh1 := (h.primep.pow_dvd_iff_le_factorization (sigma_pos 1 A h.Apos.ne').ne').mp (hh.trans hh')
    rw [hsp,factorization_eval_mul h.epos.ne' (pow_ne_zero _ h.primep.ne_zero),
      Nat.factorization_eq_zero_of_not_dvd h.pNotDvdE,Nat.factorization_pow_self h.primep,zero_add] at hh1
    exact hh1
  have hAB : B ≤ sigma 1 B := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ hB.ne')
  have hBme : m*B≤e := (Nat.mul_le_mul_left _ hAB).trans (Nat.le_of_dvd h.epos hbmd)
  have hBe : B≤e := (by simpa using Nat.mul_le_mul_right B (show 1≤m by omega) : B≤m*B).trans hBme
  have hN' : N=B*(P*p^a*C) := by rw [h.prodN,hA]; ring
  have hp0 := h.primep.pos
  have hP0 := h.primeP.pos
  have hT : 1<P*p^a*C := by
    have hh : P ≤ P*p^a*C := by
      exact (by simpa using Nat.mul_le_mul_left P (Nat.one_le_pow a p hp0) : P≤P*p^a).trans
        (by simpa using Nat.mul_le_mul_left (P*p^a) (show 1≤C by omega))
    have := h.primeP.one_lt
    omega
  have hPerf : sigma 1 N=2*N := by
    -- The same equation used to construct the reduction, reconstructed from its fields.
    rw [h.prodN]
    have hPP : P.Coprime (p^a*A) := by
      have heq : P.Coprime A := h.coprimePA
      exact (h.primeP.coprime_iff_not_dvd.mpr
        (fun hd => (not_le_of_gt h.pltP) (Nat.le_of_dvd hp0 hd))).pow_right a |>.mul_right heq
    rw [mul_assoc P, ← pow_one P, component_sigma_split h.primeP hPP, component_sigma_split h.primep h.coprimeA,
      h.supplier,h.sigA,haeq]
    have hpE := h.prodEq
    simp at hpE
    simp only [pow_one]
    rw [show g P 1=P+1 by simp [g,Finset.sum_range_succ,add_comm]]
    calc
      (P+1)*(d*P*(e*p^a)) = (d*e*(P+1))*(P*p^a) := by ring
      _ = 2*(P*(p^a*A)) := by rw [← hpE]; ring
  have hdef := sigma_strict_ratio hB hT (hN' ▸ hPerf)
  have hrr : (0:ℝ)<r := by exact_mod_cast hrP.pos
  have hCp : (sigma 1 C:ℝ) ≤ C*(1+2/(r:ℝ))^4 := by
    have hh := prod_abundancy_le (A:=A) W (fun q hq => ⟨hWp q hq,hrmin q hq⟩) hrP.pos
    have hbase : (1:ℝ)≤1+2/(r:ℝ) := by linarith only [show 0≤(2:ℝ)/(r:ℝ) by positivity]
    have he := pow_le_pow_right₀ hbase (hcard.trans ha)
    have hb0 : (0:ℝ)≤∏ q∈W, (q:ℝ)^A.factorization q := Finset.prod_nonneg (fun _ _ => by positivity)
    simpa [C] using hh.trans (mul_le_mul_of_nonneg_left he hb0)
  have hpa := sigma_le_ratio (a:=a) h.primep
  have hPP := sigma_le_ratio (a:=1) h.primeP
  have hpr : (0:ℝ)<p := by exact_mod_cast hp0
  have hPr : (0:ℝ)<P := by exact_mod_cast hP0
  have hLP : (2:ℝ)/(P:ℝ)≤2/(p:ℝ) := by
    apply (div_le_div_iff₀ hPr hpr).mpr
    have hc : (p:ℝ)≤P := by exact_mod_cast h.pltP.le
    linarith
  have hPP' : (sigma 1 P:ℝ)≤(P:ℝ)*(1+2/(p:ℝ)) :=
    (by simpa using hPP : (sigma 1 P:ℝ) ≤ (P:ℝ)*(1+2/(P:ℝ))).trans
      (mul_le_mul_of_nonneg_left (show 1+2/(P:ℝ)≤1+2/(p:ℝ) by linarith only [hLP]) hPr.le)
  have hCpos : (0:ℝ)<(C:ℝ) := by exact_mod_cast hC
  have hEq : (sigma 1 N:ℝ)=(sigma 1 P:ℝ)*(sigma 1 (p^a):ℝ)*(sigma 1 C:ℝ)*(sigma 1 B:ℝ) := by
    have hPcp : P.Coprime (p^a*A) :=
      ((h.primeP.coprime_iff_not_dvd.mpr
        (fun hd => (not_le_of_gt h.pltP) (Nat.le_of_dvd hp0 hd))).pow_right a).mul_right h.coprimePA
    have hh : sigma 1 N=sigma 1 P*(sigma 1 (p^a)*sigma 1 A) := by
      rw [show N=P*(p^a*A) by rw [h.prodN]; ring,
        isMultiplicative_sigma.map_mul_of_coprime hPcp,
        isMultiplicative_sigma.map_mul_of_coprime (h.coprimeA.pow_left a)]
    rw [hh,hSig]
    push_cast
    ring
  have habun : (2:ℝ)*B ≤ (sigma 1 B:ℝ)*((1+2/(r:ℝ))^4*(1+2/(p:ℝ))^2) := by
    have h1 := mul_le_mul hPP' hpa (by positivity : 0≤(sigma 1 (p^a):ℝ))
      (by positivity : 0≤(P:ℝ)*(1+2/(p:ℝ)))
    have h2 := mul_le_mul h1 hCp (by positivity : 0≤(sigma 1 C:ℝ)) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0≤(sigma 1 B:ℝ) by positivity)
    rw [← hEq] at h3
    have h4 : (sigma 1 N:ℝ)=2*((B:ℝ)*((P:ℝ)*(p:ℝ)^a*(C:ℝ))) := by
      exact_mod_cast (hPerf.trans (congrArg (2*·) hN'))
    rw [h4] at h3
    apply le_of_mul_le_mul_right _ (show 0<(P:ℝ)*(p:ℝ)^a*(C:ℝ) by positivity)
    convert h3 using 1 <;> ring
  have hp2 : (2:ℝ)/(p:ℝ)≤2 := (div_le_iff₀ hpr).mpr (by
    have hh : (1:ℝ)≤p := by exact_mod_cast h.primep.one_lt.le
    linarith only [hh])
  have hr2 : (2:ℝ)/(r:ℝ)≤2 := (div_le_iff₀ hrr).mpr (by
    have hh : (1:ℝ)≤r := by exact_mod_cast hrP.one_lt.le
    linarith only [hh])
  have hfin := deficit_product hB ⟨by positivity,hr2,by positivity,hp2⟩ hdef habun
  have hfin' : (1:ℝ)≤2880*(B:ℝ)/r + 16*(B:ℝ)/p := hfin.trans_eq (by ring)
  by_cases hpp : p≤32*B
  · left; omega
  · right
    have hpp' : (32:ℝ)*B<p := by exact_mod_cast (show 32*B<p by omega)
    have hterm : (16:ℝ)*B/p<1/2 := (div_lt_iff₀ hpr).mpr (by linarith)
    have hterm' : (1:ℝ)/2≤2880*(B:ℝ)/r := by linarith
    have hrr' : r≤5760*B := by
      have hh := (le_div_iff₀ hrr).mp hterm'
      exact_mod_cast (show (r:ℝ)≤5760*B by linarith)
    exact ⟨⟨r,v,m,k,hrP,hv,hm,hk,hK,hrvd,by rw [hgm,mul_comm],
      (Nat.mul_le_mul_right m hrr').trans (by nlinarith only [Nat.mul_le_mul_left 5760 hBme])⟩⟩

end OddPerfectABC
open ArithmeticFunction
namespace OddPerfectABC

lemma small_integer_bound {N P p a A d b e D : ℕ} (h : Reduction N P p a A d 0 b e D)
    (ha : a=2 ∨ a=4) :
    p ≤ (256*5760^4:ℕ)*(d^2*e)^5 := by
  have ha4 : a≤4 := by rcases ha with rfl|rfl <;> decide
  have hd2 : 1≤d^2 := Nat.one_le_pow _ _ h.dpos
  have he1 : 1≤e := h.epos
  have hd1 : 1≤d := h.dpos
  obtain h1 | ⟨r,v,m,k,hr,hv,hm,hk,hka,hrA,hg,hrme⟩ := suppliers h ha4
  · have heD : e≤(d^2*e)^5 := by
      have hl : e≤d^2*e := by simpa using Nat.mul_le_mul_right e hd2
      exact hl.trans (by simpa using (pow_le_pow_right₀ (show 1≤d^2*e from Nat.mul_pos (pow_pos h.dpos _) h.epos) (show 1≤(5:ℕ) by decide)))
    exact h1.trans ((Nat.mul_le_mul_left 5760 heD).trans (Nat.mul_le_mul_right _ (by decide)))
  let y := (r-1)*m
  have hm1 : 1≤m := hm
  have hr3 : 3≤r := by
    have h2 := hr.two_le
    by_contra! hh
    have hr2 : r=2 := by omega
    have hrd : r∣A := (by
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
      rw [hn,pow_succ]; exact dvd_mul_left _ _ : r∣r^v).trans hrA
    exact h.oddA (by simpa only [hr2] using hrd)
  have hy : 2≤y := by
    exact (show 2≤r-1 by omega).trans (by simpa [y] using Nat.mul_le_mul_left (r-1) hm1)
  have hyM : y≤5760*e := (Nat.mul_le_mul_right m (Nat.sub_le r 1)).trans hrme
  have hg1 : r^(v+1)=y*p^k+1 := by
    have hl := q_relation (by omega : 1<r) hg
    simpa [y,mul_assoc] using hl
  have hd1z : (1:ℤ)≤(d:ℤ) := by exact_mod_cast hd1
  have hyz : (2:ℤ)≤(y:ℤ) := by exact_mod_cast hy
  obtain ⟨U,V,R,hR,hpos,hcap⟩ := cert_all (x:=(p:ℤ)) (y:=(y:ℤ)) (d:=(d:ℤ)) (by positivity) hyz hd1z ha hk hka
  rw [Int.natAbs_natCast] at hR
  have hb : b=a := by have ht := h.expSplit; omega
  have hf : 2*A=e*(g p a+d) := by
    have hh := h.prodEq
    simp only [pow_zero,mul_one] at hh
    rw [h.supplier]
    nlinarith only [hh]
  have hrv1 : (r:ℤ)^v ∣ (y:ℤ)*(p:ℤ)^k+1 := by
    rw [← (show (r:ℤ)^(v+1)=(y:ℤ)*(p:ℤ)^k+1 by exact_mod_cast hg1),pow_succ]
    exact dvd_mul_right _ _
  have hrv2 : (r:ℤ)^v ∣ (e:ℤ)*((g p a:ℤ)+d) := by
    rw [← (show (2:ℤ)*A=(e:ℤ)*((g p a:ℤ)+d) by exact_mod_cast hf)]
    exact (show (r:ℤ)^v ∣ (A:ℤ) by exact_mod_cast hrA).trans (dvd_mul_left _ _)
  have hrvR : (r:ℤ)^v ∣ (e:ℤ)*R := by
    rw [← hR,mul_add]
    apply dvd_add
    · rw [← mul_assoc]
      exact hrv1.trans (dvd_mul_left _ _)
    · rw [show (e:ℤ)*(V*((g p a:ℤ)+d))=V*((e:ℤ)*((g p a:ℤ)+d)) by ring]
      exact hrv2.trans (dvd_mul_left _ _)
  have he0 : (0:ℤ)<e := by exact_mod_cast h.epos
  have hrvle : (r:ℤ)^v ≤ (e:ℤ)*R := Int.le_of_dvd (mul_pos he0 hpos) hrvR
  have hez : (0:ℤ)<(e:ℤ) := by exact_mod_cast h.epos
  have hlogi := hrvle.trans (mul_le_mul_of_nonneg_left hcap hez.le)
  have hCap : r^v ≤ e*(128*y^a*d^k) := by exact_mod_cast hlogi
  have hp1 := h.primep.pos
  have hpk : p≤p^k := by simpa using pow_le_pow_right₀ (show 1≤p by omega) hk
  have hpg : p^k≤g r v := by
    rw [hg]
    simpa using Nat.mul_le_mul_right (p^k) hm1
  have hcap' := (hpk.trans (hpg.trans (g_le_two_mul hr.two_le))).trans (Nat.mul_le_mul_left 2 hCap)
  have hq : y^a≤(5760*e)^4 := (Nat.pow_le_pow_left hyM a).trans
    (pow_le_pow_right₀ (show 1≤5760*e by omega) ha4)
  have hdK : d^k≤(d^2)^5 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hd1 (by omega)
  have hh2 := Nat.mul_le_mul (Nat.mul_le_mul_left 128 hq) hdK
  have hh3 := hcap'.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left e hh2))
  convert hh3 using 1 <;> ring

end OddPerfectABC
open ArithmeticFunction
namespace OddPerfectABC

noncomputable def L (p d t e : ℕ) : ℝ :=
  2*Real.log d+Real.log e-(t:ℝ)*Real.log p

lemma log_supplier {N P p a A d t b e D : ℕ} (h : Reduction N P p a A d t b e D) :
    Real.log P ≤ Real.log 2+(a:ℝ)*Real.log p := by
  have hle := g_le_two_mul (a:=a) h.primep.two_le
  rw [h.supplier] at hle
  have hh : P≤2*p^a := (by simpa using Nat.mul_le_mul_right P (show 1≤d from h.dpos) : P≤d*P).trans hle
  have hP : (0:ℝ)<P := by exact_mod_cast h.primeP.pos
  have hp : (0:ℝ)<p := by exact_mod_cast h.primep.pos
  have hhR : (P:ℝ)≤2*(p:ℝ)^a := by exact_mod_cast hh
  have hlog := Real.log_le_log hP hhR
  rwa [Real.log_mul two_ne_zero (by positivity),Real.log_pow] at hlog

lemma log_balance {N P p a A d t b e D : ℕ} (h : Reduction N P p a A d t b e D) :
    3*Real.log P + L p d t e - 2*Real.log 2 ≤ Real.log N := by
  have hlow := g_gt h.primep.pos h.apos
  rw [h.supplier] at hlow
  have hP : (0:ℝ)<P := by exact_mod_cast h.primeP.pos
  have hp : (0:ℝ)<p := by exact_mod_cast h.primep.pos
  have hd : (0:ℝ)<d := by exact_mod_cast h.dpos
  have he : (0:ℝ)<e := by exact_mod_cast h.epos
  have hA : (0:ℝ)<A := by exact_mod_cast h.Apos
  have hPP : (0:ℝ)<(P:ℝ)+1 := by positivity
  have hle : (p:ℝ)^a ≤ (d:ℝ)*P := by exact_mod_cast hlow.le
  have hsigle := g_le_two_mul (a:=a) h.primep.two_le
  rw [h.supplier] at hsigle
  have hle' : (d:ℝ)*P ≤ 2*(p:ℝ)^a := by exact_mod_cast hsigle
  have hL := Real.log_le_log (mul_pos hd hP) hle'
  rw [Real.log_mul hd.ne' hP.ne',Real.log_mul two_ne_zero (by positivity),Real.log_pow] at hL
  have hc : (2:ℝ)*A*(p:ℝ)^t=(d:ℝ)*e*((P:ℝ)+1) := by exact_mod_cast h.prodEq
  have hh := congrArg Real.log hc
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul two_ne_zero hA.ne',
    Real.log_mul (by positivity) hPP.ne',Real.log_mul hd.ne' he.ne',Real.log_pow] at hh
  have hPl := Real.log_le_log hP (show (P:ℝ)≤P+1 by linarith)
  have hn : (N:ℝ)=(P:ℝ)*(p:ℝ)^a*(A:ℝ) := by exact_mod_cast h.prodN
  have hhN := congrArg Real.log hn
  rw [Real.log_mul (by positivity) hA.ne',Real.log_mul hP.ne' (by positivity),Real.log_pow] at hhN
  unfold L
  linarith only [hL,hh,hPl,hhN]

lemma log_d_lower {N P p a A d t b e D : ℕ} (h : Reduction N P p a A d t b e D) :
    (t:ℝ)*Real.log p ≤ Real.log 2+Real.log d := by
  have hp : (0:ℝ)<p := by exact_mod_cast h.primep.pos
  have hd : (0:ℝ)<d := by exact_mod_cast h.dpos
  have hh : (p:ℝ)^t≤2*(d:ℝ) := by exact_mod_cast h.dLower
  have ht := Real.log_le_log (pow_pos hp _) hh
  rwa [Real.log_pow,Real.log_mul two_ne_zero hd.ne'] at ht

lemma log_small_nonzero_t {N P p a A d t b e D : ℕ} (h : Reduction N P p a A d t b e D)
    (ht : 0<t) (ha : a≤4) :
    Real.log P/20 ≤ L p d t e+3*Real.log 2 := by
  have h1 := log_supplier h
  have h2 := log_d_lower h
  have hL : 0≤Real.log p := Real.log_nonneg (by exact_mod_cast h.primep.one_lt.le)
  have hE : 0≤Real.log e := Real.log_nonneg (by exact_mod_cast (show 1≤e from h.epos))
  have h2L : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hta : (1:ℝ)≤t := by exact_mod_cast ht
  have haa : (a:ℝ)≤4 := by exact_mod_cast ha
  have h3 := mul_le_mul_of_nonneg_right hta hL
  have h4 := mul_le_mul_of_nonneg_right haa hL
  unfold L
  nlinarith only [h1,h2,h2L,hE,h3,h4,hL]

lemma log_small_zero_t {N P p a A d b e D : ℕ} (h : Reduction N P p a A d 0 b e D)
    (ha : a=2 ∨ a=4) :
    Real.log P/20 ≤ L p d 0 e + Real.log (256*5760^4)/5+Real.log 2 := by
  have h1 := log_supplier h
  have hS := small_integer_bound h ha
  have hp : (0:ℝ)<p := by exact_mod_cast h.primep.pos
  have hd : (0:ℝ)<d := by exact_mod_cast h.dpos
  have he : (0:ℝ)<e := by exact_mod_cast h.epos
  have hS' : (p:ℝ)≤(256*5760^4:ℝ)*((d:ℝ)^2*e)^5 := by exact_mod_cast hS
  have hh := Real.log_le_log hp hS'
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) he.ne', Real.log_pow] at hh
  have ha4 : (a:ℝ)≤4 := by rcases ha with rfl|rfl <;> norm_num
  have hpl : 0≤Real.log p := Real.log_nonneg (by exact_mod_cast h.primep.one_lt.le)
  have hLA := mul_le_mul_of_nonneg_right ha4 hpl
  have h2L : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  unfold L
  simp only [Nat.cast_zero,zero_mul,sub_zero]
  norm_num at hh
  linarith only [h1,hh,hLA,h2L]

theorem largest_prime_log_bound {K : ℝ} (hK : 1≤K) (habc : ABC101 K)
    {N P : ℕ} (hN : N≠0) (hperf : sigma 1 N=2*N) (ho : ¬2∣N)
    (hP : P∈N.primeFactors) (hmax : ∀ p∈N.primeFactors, p≤P) :
    (61:ℝ)/20*Real.log P ≤ Real.log N +
      (200:ℝ)/101*Real.log K + 6*Real.log 2 + Real.log (256*5760^4)/5 := by
  have hPp := Nat.prime_of_mem_primeFactors hP
  have hPP : (0:ℝ)<P := by exact_mod_cast hPp.pos
  have hPlog : 0≤Real.log P := Real.log_nonneg (by exact_mod_cast hPp.one_lt.le)
  have h2log : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hKlog : 0≤Real.log K := Real.log_nonneg hK
  have hClog : 0≤Real.log (256*5760^4) := Real.log_nonneg (by norm_num)
  have hC := (div_nonneg hClog (show (0:ℝ)≤5 by norm_num))
  have hKK : 0≤(200:ℝ)/101*Real.log K := mul_nonneg (by norm_num) hKlog
  have hPos := hPp.factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors hP)
  by_cases hOne : N.factorization P=1
  · obtain ⟨p,a,A,d,t,b,e,D,h⟩ := reduce_one hN hPp ho hperf hmax hOne
    have hbnd := log_balance h
    by_cases hlarge : 6≤a
    · have hh := high_log h (by linarith : 0<K) habc hlarge
      have hl := log_supplier h
      have hcomb : Real.log P/4 ≤ L p d t e+(200:ℝ)/101*Real.log K+(13:ℝ)/4*Real.log 2 := by
        unfold L
        linarith only [hh,hl]
      have hh : (13:ℝ)/4*Real.log P ≤ Real.log N + (200:ℝ)/101*Real.log K + (21:ℝ)/4*Real.log 2 := by linarith only [hbnd,hcomb]
      linarith only [hh,hPlog,h2log,hC]
    · have hsm : a=2 ∨ a=4 := by
        have hApos := h.apos
        obtain ⟨u,hu⟩ := h.aEven
        omega
      by_cases ht : t=0
      · subst t
        have hh := log_small_zero_t h hsm
        linarith only [hbnd,hh,h2log,hKlog]
      · have ha : a≤4 := by omega
        have hh := log_small_nonzero_t h (by omega) ha
        linarith only [hbnd,hh,h2log,hKK,hC]
  · obtain ⟨A,hA,hc,hs⟩ := split_component hN hPp
    have h2 : 2≤N.factorization P := by omega
    have ht : sigma 1 (P^N.factorization P*A)=2*(P^N.factorization P*A) := by rwa [← hs]
    have hb := component_power_bound hPp hc hA ht
    rw [← hs] at hb
    have hb' : ((P:ℝ)^N.factorization P)^2≤2*(N:ℝ) := by exact_mod_cast hb
    have hlog := Real.log_le_log (by positivity : 0<((P:ℝ)^N.factorization P)^2) hb'
    rw [Real.log_pow,Real.log_pow,Real.log_mul two_ne_zero (by exact_mod_cast hN)] at hlog
    have he : (2:ℝ)≤(N.factorization P:ℝ) := by exact_mod_cast h2
    have hle := mul_le_mul_of_nonneg_right he hPlog
    norm_num at hlog
    linarith only [hlog,hle,hPlog,h2log,hKK,hC]

/-- The exact quantifier structure of the draft: the sole external input is
the single rational abc inequality at exponent 101/100. -/
theorem largest_prime_bound (habc : ∃ K : ℝ, 0<K ∧ ABC101 K) :
    ∃ C : ℝ, 0<C ∧ ∀ N P : ℕ, N≠0 → sigma 1 N=2*N → (¬2∣N) →
      P∈N.primeFactors → (∀ p∈N.primeFactors, p≤P) →
      (P:ℝ) ≤ C*(N:ℝ)^((20:ℝ)/61) := by
  obtain ⟨K,hK,habc⟩ := habc
  let K' := max 1 K
  have hK' : 1≤K' := le_max_left _ _
  have hb : ABC101 K' := by
    intro x y hx hy hc
    exact (habc x y hx hy hc).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 K) (by positivity))
  let z := (200:ℝ)/101*Real.log K' + 6*Real.log 2 + Real.log (256*5760^4)/5
  refine ⟨Real.exp (20/61*z),Real.exp_pos _,?_⟩
  intro N P hN hf ho hp hm
  have hlog := largest_prime_log_bound hK' hb hN hf ho hp hm
  have hNp : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hPp : (0:ℝ)<P := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.exp_log hPp, Real.rpow_def_of_pos hNp,← Real.exp_add,Real.exp_le_exp]
  have hlog' : (61:ℝ)/20*Real.log P≤Real.log N+z := by dsimp only [z]; linarith only [hlog]
  clear hlog
  linarith only [hlog']

#print axioms largest_prime_bound
end OddPerfectABC