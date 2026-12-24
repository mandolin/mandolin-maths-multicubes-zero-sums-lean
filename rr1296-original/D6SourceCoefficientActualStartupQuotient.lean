import D6SourceCoefficientSelectorQuotientCast
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PolyEmbed364 AtlasD6UniversalStart AtlasD6PortMap AtlasD6CoefficientActual AtlasD6SourceLabel
noncomputable section
def quotientSubstI (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):LocalPI→+*AdjoinRoot t.poly:=
 (AdjoinRoot.mk t.poly).comp (paddedLineSubst zero v)
def quotientSubstQ (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):PP→+*AdjoinRoot (selectorPolyQ t):=
 MvPolynomial.eval₂Hom (AdjoinRoot.of (selectorPolyQ t)) (fun i=>
 AdjoinRoot.mk (selectorPolyQ t) ((paddedSelectorLine zero v i).map (Int.castRingHom ℚ)))
theorem quotientSubst_comm (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):
 (quotientCastQ t).comp (quotientSubstI t zero v)=(quotientSubstQ t zero v).comp localCoeffCast:=by
 ext i
 · simp [quotientSubstI,quotientSubstQ,paddedLineSubst,localCoeffCast,quotientCastQ_mk,AdjoinRoot.mk_C]
 · simp [quotientSubstI,quotientSubstQ,paddedLineSubst,localCoeffCast,quotientCastQ_mk]
def startupQuotientI (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):Start (AdjoinRoot t.poly):=
 mapStart (quotientSubstI t zero v) explicitStart22
def startupQuotientQ (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):Start (AdjoinRoot (selectorPolyQ t)):=
 mapStart (quotientSubstQ t zero v) labelStartP
attribute [local irreducible] explicitStart22 labelStartP
theorem startupQuotient_cast (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):
 mapStart (quotientCastQ t) (startupQuotientI t zero v)=startupQuotientQ t zero v:=by
 rw [startupQuotientI,mapStart_comp',quotientSubst_comm,←mapStart_comp',explicitStart22_exact]
 rfl
theorem quotientSubstI_eval (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ)(e:ℤ)(he:e∈t.points):
 (quotientEval t e he).comp (quotientSubstI t zero v)=
 MvPolynomial.eval (localRawRead (gamma364Raw zero (D6AtlasNeutralActual.splice atlasBase v e)) 0):=by
 unfold quotientSubstI
 rw [←RingHom.comp_assoc,quotientEval_mk,paddedLineSubst_eval]
theorem startupQuotientI_eval (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ)(e:ℤ)(he:e∈t.points):
 mapStart (quotientEval t e he) (startupQuotientI t zero v)=
 mapStart (Polynomial.evalRingHom e) (actualStartupLine zero v):=by
 rw [startupQuotientI,mapStart_comp',quotientSubstI_eval,actualStartupLine_eval]
#print axioms quotientSubst_comm
#print axioms startupQuotient_cast
#print axioms quotientSubstI_eval
#print axioms startupQuotientI_eval
end
end AtlasD6SourceMultiCRT

