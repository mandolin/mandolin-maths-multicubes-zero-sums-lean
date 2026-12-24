import D6SourceCoefficientActualStartupQuotient
import D6SourceCoefficientSpectralRingAST
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PolyEmbed364 AtlasD6CoefficientActual AtlasD6CoefficientSpectrum
noncomputable section
theorem pairFirst_lift_all (n:Nat):∃ a:AtlasD6CoefficientSpectrum.R,castP a=(pairP n).1:=by
 obtain ⟨b,hb⟩:=pairP_e_lift_all n
 obtain ⟨c,hc⟩:=pairP_ep_lift_all n
 refine ⟨b-rI*c,?_⟩
 rw [map_sub,map_mul,hb,hc]
 ring
def specQuotientI (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):
 AtlasD6CoefficientSpectrum.R→+*AdjoinRoot t.poly:=
 (quotientSubstI t zero v).comp substI
def specQuotientQ (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):
 AtlasD6CoefficientSpectrum.P→+*AdjoinRoot (selectorPolyQ t):=
 (quotientSubstQ t zero v).comp substP
theorem specQuotient_comm (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):
 (quotientCastQ t).comp (specQuotientI t zero v)=(specQuotientQ t zero v).comp castP:=by
 unfold specQuotientI specQuotientQ
 rw [←RingHom.comp_assoc,quotientSubst_comm,RingHom.comp_assoc,subst_map_comm,←RingHom.comp_assoc]
theorem specQuotient_pair_integral (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ)(n:Nat):
 ∃ a b:Polynomial ℤ,
 a.natDegree<t.points.length ∧ b.natDegree<t.points.length ∧
 a.map (Int.castRingHom ℚ)=quotientRepQ t (specQuotientQ t zero v (pairP n).1) ∧
 b.map (Int.castRingHom ℚ)=quotientRepQ t (specQuotientQ t zero v (pairP n).2):=by
 obtain ⟨a,ha⟩:=pairFirst_lift_all n
 obtain ⟨b,hb⟩:=pairP_ep_lift_all n
 refine ⟨quotientRep t (specQuotientI t zero v a),quotientRep t (specQuotientI t zero v b),quotientRep_degree _ _,quotientRep_degree _ _,?_,?_⟩
 · rw [←quotientRep_cast]
   congr 1
   exact (DFunLike.congr_fun (specQuotient_comm t zero v) a).trans (congrArg (specQuotientQ t zero v) ha)
 · rw [←quotientRep_cast]
   congr 1
   exact (DFunLike.congr_fun (specQuotient_comm t zero v) b).trans (congrArg (specQuotientQ t zero v) hb)
#print axioms pairFirst_lift_all
#print axioms specQuotient_comm
#print axioms specQuotient_pair_integral
end
end AtlasD6SourceMultiCRT

