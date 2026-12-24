import D6SourceSevenGammaInterfaceEval
import D6SourceSevenGauss
set_option linter.all false
namespace AtlasD6SevenInterface
open Polynomial
variable {A B:Type*}[CommRing A][CommRing B]
theorem polynomial_map_kernel_const (f:A→+*B)(k:A)(hk:∀a,f a=0↔k∣a)(F:A[X]):
 F.map f=0↔C k∣F:=by
 rw [C_dvd_iff_dvd_coeff]
 constructor
 · intro h i
   apply (hk _).1
   have hi:=congrArg (fun p:B[X]=>p.coeff i) h
   simpa using hi
 · intro h
   ext i
   rw [coeff_map,coeff_zero]
   exact (hk _).2 (h i)
noncomputable def baseReduce (σ:Type*)(p:Nat):MvPolynomial (Fin 3⊕σ) ℤ→+*MvPolynomial (Fin 3⊕σ) (ZMod p):=
 MvPolynomial.map (Int.castRingHom (ZMod p))
noncomputable def fullReduce (σ:Type*)(p:Nat):
 (MvPolynomial (Fin 3⊕σ) ℤ)[X][X]→+*(MvPolynomial (Fin 3⊕σ) (ZMod p))[X][X]:=
 Polynomial.mapRingHom (Polynomial.mapRingHom (baseReduce σ p))
theorem fullReduce_surj (σ:Type*)(p:Nat):Function.Surjective (fullReduce σ p):=by
 apply Polynomial.map_surjective
 apply Polynomial.map_surjective
 exact MvPolynomial.map_surjective _ ZMod.intCast_surjective
theorem fullReduce_kernel (σ:Type*)(p:Nat)(f:(MvPolynomial (Fin 3⊕σ) ℤ)[X][X]):
 fullReduce σ p f=0↔(p:(MvPolynomial (Fin 3⊕σ) ℤ)[X][X])∣f:=by
 have h0:∀a:MvPolynomial (Fin 3⊕σ) ℤ,baseReduce σ p a=0↔(p:MvPolynomial (Fin 3⊕σ) ℤ)∣a:=by
   intro a
   simpa only [baseReduce,map_natCast] using (AtlasD6SevenActual.coeff_prime_dvd p a).symm
 have h1:∀a:(MvPolynomial (Fin 3⊕σ) ℤ)[X],a.map (baseReduce σ p)=0↔(p:(MvPolynomial (Fin 3⊕σ) ℤ)[X])∣a:=by
   intro a;simpa only [map_natCast] using polynomial_map_kernel_const (baseReduce σ p) _ h0 a
 change Polynomial.map (Polynomial.mapRingHom (baseReduce σ p)) f=0↔_
 exact (by simpa only [map_natCast] using
   polynomial_map_kernel_const (Polynomial.mapRingHom (baseReduce σ p)) _ h1 f)
theorem fullReduce_rel (σ:Type*)(p:Nat):
 fullReduce σ p (rel (gammaP σ ℤ))=rel (gammaP σ (ZMod p)):=by
 simp [fullReduce,baseReduce,rel,gammaP,map_mul,map_sub,map_add,map_pow,map_ofNat]
#print axioms fullReduce_kernel
#print axioms fullReduce_rel
end AtlasD6SevenInterface

