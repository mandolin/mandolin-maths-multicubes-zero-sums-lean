import D6SourceCoefficientStartupNormAST
import D6SourceCoefficientActualStartupQuotient
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PolyEmbed364 AtlasD6UniversalStart AtlasD6PolyPoints364 AtlasD6SourceLabel AtlasD6PolyQ D6RationalStartupAST
noncomputable section
def source137Quotient (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):AtlasD6GenericStart.P→+*AdjoinRoot (selectorPolyQ t):=
 (quotientSubstQ t zero v).comp liftP
theorem actualQ_quotientAST (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):
 qAST (source137Quotient t zero v)=(startupQuotientQ t zero v).q:=by
 rw [←q_map]
 rfl
theorem actualQ_quotientAST_integral (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):
 quotientRepQ t (qAST (source137Quotient t zero v))=
 Polynomial.map (Int.castRingHom ℚ) (quotientRep t (startupQuotientI t zero v).q):=by
 rw [actualQ_quotientAST,←quotientRep_cast]
 exact congrArg (quotientRepQ t) (congrArg Start.q (startupQuotient_cast t zero v)).symm
theorem actualQ_quotientAST_degree (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):
 (quotientRepQ t (qAST (source137Quotient t zero v))).natDegree<t.points.length:=
 quotientRepQ_degree _ _
#print axioms actualQ_quotientAST
#print axioms actualQ_quotientAST_integral
#print axioms actualQ_quotientAST_degree
end
end AtlasD6SourceMultiCRT

