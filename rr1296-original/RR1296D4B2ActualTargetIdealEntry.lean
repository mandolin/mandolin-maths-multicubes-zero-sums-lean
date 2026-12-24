import RR1296D4B2TargetLattice
import RR1296D4B2ActualIdealIndex
import Mathlib.RingTheory.Coprime.Lemmas
namespace RR1296D4B2ActualTargetIdealEntry
open Polynomial RR1296D4B2ActualTargetInterpolation RR1296D4B2ActualTargetModulo RR1296D4B2ActualMonicTarget RR1296D4B2AllPrimeTarget RR1296D4B2TargetLattice RR1296D4B2ActualInverseIdeal RR1296D4B2ActualIdealIndex
theorem coprime_of_all_prime_cast_nonzero (n : ℕ) (d : ℤ)
    (h : ∀ p : ℕ, p.Prime→p∣n→(d:ZMod p)≠0) : IsCoprime (n:ℤ) d := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hn
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hn
  have E : (p:ℤ)∣(Int.gcd (n:ℤ) d:ℤ) := Int.natCast_dvd_natCast.mpr hdiv
  have hpn : p∣n := Int.natCast_dvd_natCast.mp (E.trans (Int.gcd_dvd_left _ _))
  have hpd : (p:ℤ)∣d := E.trans (Int.gcd_dvd_right _ _)
  exact h p hp hpn ((CharP.intCast_eq_zero_iff (ZMod p) p d).mpr hpd)
theorem prime_gt_three_of_coprime_six (n p : ℕ) (H : ℤ) (h : IsCoprime (n:ℤ) (6*H))
    (hp : p.Prime) (hpn : p∣n) : 3<p := by
  by_contra hn
  have hsmall : p=2∨p=3 := by have hp2 := hp.two_le; omega
  have h6 : p∣6 := by rcases hsmall with rfl|rfl <;> decide
  obtain ⟨a,b,hab⟩ := h
  have h1 : (p:ℤ)∣(n:ℤ) := Int.natCast_dvd_natCast.mpr hpn
  have h2 : (p:ℤ)∣(6:ℤ) := Int.natCast_dvd_natCast.mpr h6
  have hd : (p:ℤ)∣1 := by rw [←hab]; exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h2 _) _)
  have hdN : p∣1 := Int.natCast_dvd_natCast.mp hd
  exact hp.ne_one (Nat.dvd_one.mp hdN)
theorem sourceP_map (n : ℕ) : (targetP:ℤ[X]).map (Int.castRingHom (ZMod n))=(targetP:(ZMod n)[X]) := by simp [targetP,map_ofNat]
theorem eval_source_f_mod (g : ℤ[X]) (n : ℕ) (t : ℤ) :
    (((g^3-targetP).eval t:ℤ):ZMod n)=((g.map (Int.castRingHom (ZMod n)))^3-targetP).eval (t:ZMod n) := by
  rw [←sourceP_map,←Polynomial.map_pow,←Polynomial.map_sub]
  exact (eval_map_apply (Int.castRingHom (ZMod n)) t).symm
theorem derivative_source_f_mod (g : ℤ[X]) (n : ℕ) (t : ℤ) :
    (((g^3-targetP).derivative.eval t:ℤ):ZMod n)=((g.map (Int.castRingHom (ZMod n)))^3-targetP).derivative.eval (t:ZMod n) := by
  rw [←sourceP_map,←Polynomial.map_pow,←Polynomial.map_sub,derivative_map]
  exact (eval_map_apply (Int.castRingHom (ZMod n)) t).symm
theorem actual_lattice_ideal_entry (n : ℕ) (hn : 0<n) (H S Z : ℤ) (hc : IsCoprime (n:ℤ) (6*H))
    (he : (4:ZMod n)*(Z:ZMod n)^3-(S:ZMod n)^6+(H:ZMod n)^6=0) :
    ∃ t y : ℤ, (S:ZMod n)=(H:ZMod n)*(1+18*(t:ZMod n)) ∧
      (Z:ZMod n)=3*(H:ZMod n)^2*(y:ZMod n) ∧
      ∀ h : ℤ[X], h.natDegree<11 → let g := integerTargetLattice n t y h; let f : ℤ[X] := g^3-targetP;
       (n:ℤ)∣f.eval t ∧ IsCoprime (n:ℤ) (f.derivative.eval t) ∧
       Nat.card (AdjoinRoot f ⧸ sourceIdeal f n t)=n ∧
       sourceIdeal f n t*Ideal.span ({AdjoinRoot.of f (n:ℤ),AdjoinRoot.mk f (sourceQuotient f t)}:Set (AdjoinRoot f))=
         Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f)) := by
  obtain ⟨t,y,ht,hy,hP⟩ := original_target_integer_lifts n hn H S Z hc he
  refine ⟨t,y,ht,hy,fun h hd=>?_⟩
  let g := integerTargetLattice n t y h
  let f : ℤ[X] := g^3-targetP
  change (n:ℤ)∣f.eval t ∧ IsCoprime (n:ℤ) (f.derivative.eval t) ∧ _
  have E0 : (n:ℤ)∣f.eval t := by
    apply (CharP.intCast_eq_zero_iff (ZMod n) n (f.eval t)).mp
    rw [show f=g^3-targetP by rfl,eval_source_f_mod]
    rw [show g=integerTargetLattice n t y h by rfl,lattice_same_map_at_divisor n n (dvd_refl n)]
    simp only [eval_sub,eval_pow,targetSeed_value_same_modulus,hP,sub_self]
  have E1 : IsCoprime (n:ℤ) (f.derivative.eval t) := by
    apply coprime_of_all_prime_cast_nonzero
    intro p hp hpn
    letI : Fact p.Prime := ⟨hp⟩
    have hp3 := prime_gt_three_of_coprime_six n p H hc hp hpn
    have HH := targetSeed_all_primes n hn t y hP p hpn hp3
    exact fun e=>HH.2 (by simpa only [f,derivative_source_f_mod,g,lattice_same_map_at_divisor n p hpn] using e)
  refine ⟨E0,E1,actual_source_ideal_index f n hn t E0,?_⟩
  exact actual_source_complementary_ideal f n t E0 E1
#print axioms actual_lattice_ideal_entry
end RR1296D4B2ActualTargetIdealEntry

