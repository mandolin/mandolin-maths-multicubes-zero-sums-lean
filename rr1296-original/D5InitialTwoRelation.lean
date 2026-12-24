import D5AtlasInitialFamilyDirection
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
namespace D5InitialTwoRelation
set_option maxHeartbeats 1000000
open Polynomial
variable {K:Type}[Field K][Algebra ℚ K]
/-- Split four-variable evaluation into one polynomial variable and the
three chosen independent coordinates. -/
theorem split_eval {ι:Type}(x:ι→K)(z:K)(f:MvPolynomial (Option ι) ℚ):
    Polynomial.eval₂ (MvPolynomial.aeval x).toRingHom z ((MvPolynomial.optionEquivLeft ℚ ι) f)=
      MvPolynomial.aeval (fun o=>o.elim z x) f:=by
  let e:=MvPolynomial.optionEquivLeft ℚ ι
  let φ: MvPolynomial ι ℚ→+*K:=(MvPolynomial.aeval x).toRingHom
  have H:(Polynomial.eval₂RingHom φ z).comp e.toRingHom=(MvPolynomial.aeval (fun o=>o.elim z x)).toRingHom:=by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [e,φ,MvPolynomial.optionEquivLeft_C]
    · intro o
      cases o <;> simp [e,φ,MvPolynomial.optionEquivLeft_X_none,MvPolynomial.optionEquivLeft_X_some]
  exact DFunLike.congr_fun H f

/-- Irreducible f, with f not dividing g, cannot have a common zero
at a tuple whose three other coordinates are algebraically independent.
Proof uses actual Gauss lemma after isolating the omitted variable. -/
theorem no_independent_three (x:Fin 3→K)(z:K)(f g:MvPolynomial (Option (Fin 3)) ℚ)
    (hInd:AlgebraicIndependent ℚ x)(hf:Irreducible f)(hfg:¬f∣g)
    (hF:MvPolynomial.aeval (fun o=>o.elim z x) f=0)
    (hG:MvPolynomial.aeval (fun o=>o.elim z x) g=0):False:=by
  let R:=MvPolynomial (Fin 3) ℚ
  let F:=FractionRing R
  let e:=MvPolynomial.optionEquivLeft ℚ (Fin 3)
  let p:R[X]:=e f
  let q:R[X]:=e g
  let φ:R→+*K:=(MvPolynomial.aeval x).toRingHom
  have hφ:Function.Injective φ:=algebraicIndependent_iff_injective_aeval.mp hInd
  have hp:Irreducible p:=hf.map e.toRingEquiv
  have hpe:eval₂ φ z p=0:=by rw [show eval₂ φ z p=_ from split_eval x z f];exact hF
  have hqe:eval₂ φ z q=0:=by rw [show eval₂ φ z q=_ from split_eval x z g];exact hG
  have hpdeg:p.natDegree≠0:=by
    intro H
    have E:=eq_C_of_natDegree_eq_zero H
    rw [E,eval₂_C] at hpe
    apply hp.ne_zero
    rw [E,(hφ (by simpa using hpe):p.coeff 0=0),C_0]
  have hprim:p.IsPrimitive:=hp.isPrimitive hpdeg
  have hpF:Irreducible (p.map (algebraMap R F)):=(hprim.irreducible_iff_irreducible_map_fraction_map (K:=F)).mp hp
  have hnd:¬(p.map (algebraMap R F))∣q.map (algebraMap R F):=by
    intro E
    have E':p∣q:=hprim.dvd_of_fraction_map_dvd_fraction_map (K:=F) E
    apply hfg
    obtain ⟨a,ha⟩:=E'
    exact ⟨e.symm a,e.injective (by simpa [p,q,map_mul] using ha)⟩
  have hcop:IsCoprime (p.map (algebraMap R F)) (q.map (algebraMap R F)):=
    (hpF.isCoprime_or_dvd _).resolve_right hnd
  let ψ:F→+*K:=IsFractionRing.lift hφ
  have Hψ:ψ.comp (algebraMap R F)=φ:=by
    apply RingHom.ext
    intro a
    change ψ (algebraMap R F a)=φ a
    exact IsFractionRing.lift_algebraMap hφ a
  have E1:eval₂ ψ z (p.map (algebraMap R F))=0:=by rw [eval₂_map,Hψ];exact hpe
  have E2:eval₂ ψ z (q.map (algebraMap R F))=0:=by rw [eval₂_map,Hψ];exact hqe
  obtain ⟨a,b,H⟩:=hcop
  have H':=congrArg (eval₂RingHom ψ z) H
  simp only [map_add,map_mul,map_one,show (eval₂RingHom ψ z) (p.map (algebraMap R F))=0 from E1,show (eval₂RingHom ψ z) (q.map (algebraMap R F))=0 from E2,mul_zero,add_zero] at H'
  exact zero_ne_one H'
#print axioms split_eval
#print axioms no_independent_three
end D5InitialTwoRelation

