import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Quotient.Operations
set_option linter.all false
namespace AtlasD6SevenInterface
open Polynomial
variable {R:Type*}[CommRing R][IsDomain R][UniqueFactorizationMonoid R]
noncomputable def rel (P:R):R[X][X]:=C (X:R[X])*X-C (C P)
theorem rel_irreducible (P:R)(hP:P≠0):Irreducible (rel P):=by
 unfold rel
 rw [sub_eq_add_neg,←map_neg]
 apply Polynomial.irreducible_C_mul_X_add_C X_ne_zero
 apply (Polynomial.irreducible_X : Irreducible (X:R[X])).isRelPrime_iff_not_dvd.2
 intro h
 have h0:((-C P):R[X]).coeff 0=0:=(Polynomial.X_dvd_iff).1 h
 exact hP (by simpa using h0)
theorem rel_prime (P:R)(hP:P≠0):Prime (rel P):=(rel_irreducible P hP).prime
abbrev ringOf (P:R):=R[X][X]⧸Ideal.span {rel P}
theorem rel_ideal_prime (P:R)(hP:P≠0):(Ideal.span {rel P}:Ideal R[X][X]).IsPrime:=by
 exact (Ideal.span_singleton_prime (rel_prime P hP).ne_zero).2 (rel_prime P hP)
theorem interface_domain (P:R)(hP:P≠0):IsDomain (ringOf P):=by
 unfold ringOf
 letI :(Ideal.span {rel P}:Ideal R[X][X]).IsPrime:=rel_ideal_prime P hP
 infer_instance
#print axioms rel_prime
#print axioms interface_domain
end AtlasD6SevenInterface


