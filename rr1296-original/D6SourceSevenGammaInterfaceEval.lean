import D6SourceSevenGammaInterfaceDomain
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
set_option linter.all false
namespace AtlasD6SevenInterface
open Polynomial
variable {R B:Type*}[CommRing R][IsDomain R][UniqueFactorizationMonoid R][CommRing B]
noncomputable def nGen (P:R):ringOf P:=Ideal.Quotient.mk _ (C (X:R[X]))
noncomputable def qGen (P:R):ringOf P:=Ideal.Quotient.mk _ X
noncomputable def baseGen (P a:R):ringOf P:=Ideal.Quotient.mk _ (C (C a))
noncomputable def evalRQ (f:R→+*B)(n q:B):R[X][X]→+*B:=
 Polynomial.eval₂RingHom (Polynomial.eval₂RingHom f n) q
theorem evalRQ_rel (P:R)(f:R→+*B)(n q:B):evalRQ f n q (rel P)=n*q-f P:=by
 simp [evalRQ,rel,map_mul,map_sub]
noncomputable def interfaceEval (P:R)(f:R→+*B)(n q:B)(h:n*q=f P):ringOf P→+*B:=
 Ideal.Quotient.lift _ (evalRQ f n q) (by
   intro x hx
   rcases Ideal.mem_span_singleton.mp hx with ⟨y,rfl⟩
   rw [map_mul,evalRQ_rel,h,sub_self,zero_mul])
theorem interfaceEval_n (P:R)(f:R→+*B)(n q:B)(h:n*q=f P):
 interfaceEval P f n q h (nGen P)=n:=by simp [interfaceEval,nGen,evalRQ]
theorem interfaceEval_q (P:R)(f:R→+*B)(n q:B)(h:n*q=f P):
 interfaceEval P f n q h (qGen P)=q:=by simp [interfaceEval,qGen,evalRQ]
theorem interfaceEval_base (P a:R)(f:R→+*B)(n q:B)(h:n*q=f P):
 interfaceEval P f n q h (baseGen P a)=f a:=by simp [interfaceEval,baseGen,evalRQ]
noncomputable def gammaP (σ:Type*) (R:Type*)[CommRing R]:MvPolynomial (Fin 3⊕σ) R:=
 4*(MvPolynomial.X (Sum.inl (2:Fin 3)))^3-(MvPolynomial.X (Sum.inl (1:Fin 3)))^6+(MvPolynomial.X (Sum.inl (0:Fin 3)))^6
theorem gammaP_ne_zero (σ:Type*) (R:Type*)[CommRing R][Nontrivial R]:
 gammaP σ R≠0:=by
 classical
 let f:Fin 3⊕σ→R:=fun i=>if i=Sum.inl (0:Fin 3) then 1 else 0
 have he:MvPolynomial.eval f (gammaP σ R)=1:=by simp [gammaP,f]
 intro hz
 rw [hz,map_zero] at he
 exact zero_ne_one he
abbrev GammaInterface (σ:Type*)(R:Type*)[CommRing R][IsDomain R][UniqueFactorizationMonoid R]:=ringOf (gammaP σ R)
theorem gammaInterface_domain (σ:Type*) (R:Type*)[CommRing R][IsDomain R][UniqueFactorizationMonoid R]:
 IsDomain (GammaInterface σ R):=interface_domain _ (gammaP_ne_zero σ R)
theorem integerInterface_domain (σ:Type*):IsDomain (GammaInterface σ ℤ):=gammaInterface_domain σ ℤ
theorem primeResidueInterface_domain (σ:Type*) (p:Nat)[Fact p.Prime]:
 IsDomain (GammaInterface σ (ZMod p)):=gammaInterface_domain σ (ZMod p)
#print axioms interfaceEval_n
#print axioms interfaceEval_q
#print axioms integerInterface_domain
#print axioms primeResidueInterface_domain
end AtlasD6SevenInterface

