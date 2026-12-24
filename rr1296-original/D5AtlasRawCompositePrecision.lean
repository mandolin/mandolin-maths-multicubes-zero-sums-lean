import D5AtlasRawPhysicalGuardScales
import Mathlib.Data.Nat.Factorization.Basic
namespace D5AtlasRawCompositePrecision
open D5AtlasRawEndpointCRT D5AtlasRawJointSeven
/-- From the SAME prime powers, obtain exact comparison modulo
    any composite modulus whose prime factors are in S. -/
theorem congruence_composite (M:ℕ)(hM:M≠0)(S:Finset ℕ)(n:ℕ→ℕ)
    (hSup:∀ p,p.Prime→p∣M→p∈S)(hn:∀ p∈S,M.factorization p≤n p)
    (x a:ℤ)(H:∀ p∈S,(x:ZMod (p^n p))=(a:ZMod (p^n p))):
    (x:ZMod M)=(a:ZMod M):=by
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  by_cases hz:(a-x).natAbs=0
  · rw [hz];exact dvd_zero M
  · apply (Nat.factorization_prime_le_iff_dvd hM hz).1
    intro p hp
    by_cases Hp:p∣M
    · have hs:=hSup p hp Hp
      have HD:((p^n p:ℕ):ℤ)∣a-x:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (H p hs)
      have Hnat:p^n p∣(a-x).natAbs:=by exact_mod_cast Int.natAbs_dvd_natAbs.mpr HD
      exact (hn p hs).trans ((hp.pow_dvd_iff_le_factorization hz).1 Hnat)
    · rw [Nat.factorization_eq_zero_of_not_dvd Hp]
      exact Nat.zero_le _
/-- Evaluation of an arbitrary actual integral multivariate
    polynomial preserves the same composite-modulus comparison. -/
theorem composite_eval (M:ℕ)(x a:Fin 6→ℤ)(H:∀ i,(x i:ZMod M)=(a i:ZMod M))
    (f:D5AtlasRawIntegralPolys.PZ ℤ):
    ((MvPolynomial.eval x f:ℤ):ZMod M)=((MvPolynomial.eval a f:ℤ):ZMod M):=by
  rw [←eval_cast,←eval_cast]
  have E:(fun i=>(x i:ZMod M))=fun i=>(a i:ZMod M):=funext H
  rw [E]
/-- A denominator known to divide the base numerator never needs a
    new independent integral witness. If the input coordinates
    agree modulo D*L, the same polynomial quotient is integral
    and agrees modulo L, for any fixed signed numerator D>0. -/
theorem quotient_preserve (D L:ℕ)(hD:D≠0)(x a:Fin 6→ℤ)
    (H:∀ i,(x i:ZMod (D*L))=(a i:ZMod (D*L)))
    (f:D5AtlasRawIntegralPolys.PZ ℤ)(za:ℤ)(ha:MvPolynomial.eval a f=(D:ℤ)*za):
    ∃ z:ℤ,MvPolynomial.eval x f=(D:ℤ)*z∧(z:ZMod L)=(za:ZMod L):=by
  have H0:=composite_eval (D*L) x a H f
  have HD:((D*L:ℕ):ℤ)∣MvPolynomial.eval a f-MvPolynomial.eval x f:=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 H0
  obtain ⟨k,hk⟩:=HD
  let z:=za-(L:ℤ)*k
  refine ⟨z,?_,?_⟩
  · rw [ha,Int.natCast_mul] at hk
    dsimp [z]
    linear_combination -hk
  · apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
    refine ⟨k,?_⟩
    dsimp [z]
    ring
/-- The same x obtained by joint guard selection transports every
    requested integer polynomial quotient and its individual
    congruence simultaneously, with a COMMON denominator D. -/
theorem all_quotients {k:ℕ}(D L:ℕ)(hD:D≠0)(x a:Fin 6→ℤ)
    (H:∀ i,(x i:ZMod (D*L))=(a i:ZMod (D*L)))
    (f:Fin k→D5AtlasRawIntegralPolys.PZ ℤ)(za:Fin k→ℤ)
    (ha:∀ i,MvPolynomial.eval a (f i)=(D:ℤ)*za i):
    ∃ z:Fin k→ℤ,(∀ i,MvPolynomial.eval x (f i)=(D:ℤ)*z i)∧
      ∀ i,(z i:ZMod L)=(za i:ZMod L):=by
  choose z hz using fun i=>quotient_preserve D L hD x a H (f i) (za i) (ha i)
  exact ⟨z,fun i=>(hz i).1,fun i=>(hz i).2⟩
#print axioms congruence_composite
#print axioms composite_eval
#print axioms quotient_preserve
#print axioms all_quotients
end D5AtlasRawCompositePrecision

