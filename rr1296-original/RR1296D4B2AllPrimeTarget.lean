import RR1296D4B2ActualMonicTarget
import RR1296D4B2ActualTargetModulo
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Totient
namespace RR1296D4B2AllPrimeTarget
open Polynomial RR1296D4B2ActualTargetInterpolation RR1296D4B2ActualMonicTarget
noncomputable def targetDerivative (n : ℕ) {K : Type*} [CommRing K] (t : K) : K := 1-(1+18*t)^n.totient
noncomputable def targetSeed (n : ℕ) (t y : ℤ) : ℤ[X] := prescribedMonic t y (targetDerivative n t)
theorem allprime_derivative_good (n p : ℕ) [hp : Fact p.Prime] (hn : 0<n) (hpn : p∣n) (hp3 : 3<p)
    (t y : ZMod p) (hy : y^3=(targetP : (ZMod p)[X]).eval t) :
    3*y^2*targetDerivative n t≠(1+18*t)^5 := by
  have hp3nz : (3:ZMod p)≠0 := by
    intro hz
    have hd : p∣3 := (ZMod.natCast_eq_zero_iff 3 p).mp hz
    exact (not_le_of_gt hp3) (Nat.le_of_dvd (by decide) hd)
  by_cases hs : 1+18*t=0
  · have hy0 : y≠0 := by
      intro e
      have H := congrArg (eval t : (ZMod p)[X]→ZMod p) (targetP_identity (K:=ZMod p))
      simp only [eval_mul,eval_sub,eval_add,eval_pow,eval_ofNat,eval_one,eval_X] at H
      rw [←hy,e,hs] at H
      norm_num at H
    unfold targetDerivative
    rw [hs,zero_pow (Nat.totient_pos.mpr hn).ne',sub_zero,mul_one,zero_pow (by decide : 5≠0)]
    exact mul_ne_zero hp3nz (pow_ne_zero 2 hy0)
  · obtain ⟨k,hk⟩ : p-1∣n.totient := by rw [←Nat.totient_prime hp.out]; exact Nat.totient_dvd_of_dvd hpn
    have E : (1+18*t)^n.totient=1 := by rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one hs,one_pow]
    unfold targetDerivative
    rw [E,sub_self,mul_zero]
    exact Ne.symm (pow_ne_zero 5 hs)
theorem targetP_eval_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (x : R) :
    f ((targetP : R[X]).eval x)=(targetP : S[X]).eval (f x) := by simp [targetP,map_ofNat]
theorem actual_targetSeed_monic_degree (n : ℕ) (t y : ℤ) : (targetSeed n t y).Monic∧(targetSeed n t y).natDegree=11 :=
  prescribedMonic_monic_degree t y (targetDerivative n t)
theorem targetSeed_map {K : Type*} [CommRing K] (n : ℕ) (t y : ℤ) :
    (targetSeed n t y).map (Int.castRingHom K)=prescribedMonic (t:K) (y:K) (targetDerivative n (t:K)) := by
  simp [targetSeed,prescribedMonic,targetDerivative,map_add,map_sub,map_mul,map_pow,Int.cast_sub,Int.cast_mul,Int.cast_pow,C_ofNat,map_ofNat]
theorem targetSeed_value_same_modulus (n : ℕ) (t y : ℤ) :
    ((targetSeed n t y).map (Int.castRingHom (ZMod n))).eval (t:ZMod n)=(y:ZMod n) := by
  rw [targetSeed_map,prescribedMonic_eval]
theorem targetSeed_all_primes (n : ℕ) (hn : 0<n) (t y : ℤ)
    (hy : (y:ZMod n)^3=(targetP : (ZMod n)[X]).eval (t:ZMod n))
    (p : ℕ) [Fact p.Prime] (hpn : p∣n) (hp3 : 3<p) :
    let g := (targetSeed n t y).map (Int.castRingHom (ZMod p))
    (g^3-targetP).eval (t:ZMod p)=0 ∧ (g^3-targetP).derivative.eval (t:ZMod p)≠0 := by
  let f := ZMod.castHom hpn (ZMod p)
  have H := congrArg f hy
  rw [map_pow,targetP_eval_map] at H
  have hyy : (y:ZMod p)^3=(targetP : (ZMod p)[X]).eval (t:ZMod p) := by simpa [f] using H
  have hh := allprime_derivative_good n p hn hpn hp3 (t:ZMod p) (y:ZMod p) hyy
  dsimp only
  rw [targetSeed_map]
  constructor
  · simp [hyy,prescribedMonic_eval]
  · rw [derivative_sub,derivative_pow,targetP_derivative]
    simp only [eval_sub,eval_mul,eval_pow,eval_ofNat,eval_add,eval_one,eval_X,prescribedMonic_eval,prescribedMonic_derivative]
    simpa [eval_C] using sub_ne_zero.mpr hh
#print axioms allprime_derivative_good
#print axioms targetSeed_all_primes
end RR1296D4B2AllPrimeTarget

