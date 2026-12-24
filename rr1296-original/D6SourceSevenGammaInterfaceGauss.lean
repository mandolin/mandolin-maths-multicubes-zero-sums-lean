import D6SourceSevenGammaInterfaceReduction
import D6SourceSevenGammaInterfaceInduced
set_option linter.all false
namespace AtlasD6SevenInterface
open Polynomial
noncomputable def gammaReduce (σ:Type*)(p:Nat)[Fact p.Prime]:
 GammaInterface σ ℤ→+*GammaInterface σ (ZMod p):=
 induceRelation (fullReduce σ p) (rel (gammaP σ ℤ)) (rel (gammaP σ (ZMod p))) (fullReduce_rel σ p)
theorem gammaReduce_kernel (σ:Type*)(p:Nat)[Fact p.Prime](a:GammaInterface σ ℤ):
 gammaReduce σ p a=0↔(p:GammaInterface σ ℤ)∣a:=by
 have h:=induceRelation_kernel (fullReduce σ p) (rel (gammaP σ ℤ)) (rel (gammaP σ (ZMod p)))
   (fullReduce_rel σ p) (fullReduce_surj σ p)
   (p:(MvPolynomial (Fin 3⊕σ) ℤ)[X][X]) (fullReduce_kernel σ p) a
 simpa only [gammaReduce,map_natCast] using h
theorem gammaReduce_residue_char (σ:Type*)(p:Nat)[Fact p.Prime]:
 CharP (GammaInterface σ (ZMod p)) p:=by
 letI : IsDomain (GammaInterface σ (ZMod p)):=primeResidueInterface_domain σ p
 apply (CharP.charP_iff_prime_eq_zero (R:=GammaInterface σ (ZMod p)) Fact.out).2
 let f:ZMod p→+*GammaInterface σ (ZMod p):=(Ideal.Quotient.mk _).comp
   (Polynomial.C.comp (Polynomial.C.comp MvPolynomial.C))
 have h:=congrArg f (CharP.cast_eq_zero (ZMod p) p)
 simpa only [map_natCast,map_zero] using h
theorem nat_nonzero_of_int_eval {A:Type*}[CommRing A] (ev:A→+*ℤ)(p:Nat)(hp:p≠0):(p:A)≠0:=by
 intro h
 have hz:=congrArg ev h
 simp only [map_natCast,map_zero] at hz
 exact hp (by exact_mod_cast hz)
theorem gammaConstant_prime (σ:Type*)(p:Nat)[Fact p.Prime]:
 Prime (p:GammaInterface σ ℤ):=by
 letI : IsDomain (GammaInterface σ ℤ):=integerInterface_domain σ
 letI : IsDomain (GammaInterface σ (ZMod p)):=primeResidueInterface_domain σ p
 have hn:(p:GammaInterface σ ℤ)≠0:=by
  classical
  let f:MvPolynomial (Fin 3⊕σ) ℤ→+*ℤ:=MvPolynomial.eval (fun i=>if i=Sum.inl (0:Fin 3) then 1 else 0)
  have hf:f (gammaP σ ℤ)=1:=by simp [f,gammaP]
  let ev:GammaInterface σ ℤ→+*ℤ:=interfaceEval (gammaP σ ℤ) f 1 1 (by simpa using hf.symm)
  exact nat_nonzero_of_int_eval (A:=GammaInterface σ ℤ) ev p (Fact.out : p.Prime).ne_zero
 exact prime_of_exact_kernel (A:=GammaInterface σ ℤ) (B:=GammaInterface σ (ZMod p)) (gammaReduce σ p) (p:GammaInterface σ ℤ) (gammaReduce_kernel σ p) hn
theorem interface_gauss_cancel (σ:Type*)(p:Nat)[Fact p.Prime](k:Nat)(f g:GammaInterface σ ℤ)
 (hf:gammaReduce σ p f≠0)(h:(p:GammaInterface σ ℤ)^k∣f*g):(p:GammaInterface σ ℤ)^k∣g:=by
 letI : IsDomain (GammaInterface σ ℤ) := integerInterface_domain σ
 exact (gammaConstant_prime σ p).pow_dvd_of_dvd_mul_left k (fun h=>hf ((gammaReduce_kernel σ p _).2 h)) h
#print axioms gammaReduce_kernel
#print axioms gammaReduce_residue_char
#print axioms gammaConstant_prime
#print axioms interface_gauss_cancel
end AtlasD6SevenInterface




