import D6SourceCoefficientActualStartupASTAll22
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial AtlasD6UniversalStart AtlasD6PortMap AtlasD6FourMap AtlasD6SourceLabel D6Tag1ActualUpperPorts D6FormalActualPorts
noncomputable section
def extractedQuotientRep (t:EvalTree)(a:AdjoinRoot (selectorPolyQ t)):Polynomial ℤ:=
 ∑ i ∈ Finset.range t.points.length,Polynomial.monomial i ((quotientRepQ t a).coeff i).num
theorem extractedQuotientRep_cast (t:EvalTree)(a:AdjoinRoot t.poly):
 extractedQuotientRep t (quotientCastQ t a)=quotientRep t a:=by
 ext i
 unfold extractedQuotientRep
 simp only [Polynomial.finsetSum_coeff,quotientRep_cast,Polynomial.coeff_map]
 simp only [Rat.num_intCast,Polynomial.coeff_monomial,Finset.sum_ite_eq']
 by_cases h:i<t.points.length
 · simp [Finset.mem_range.mpr h]
 · simp only [Finset.mem_range,if_neg h]
   symm
   exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (quotientRep_degree t a) (Nat.le_of_not_gt h))
def extractQuotientI (t:EvalTree)(a:AdjoinRoot (selectorPolyQ t)):AdjoinRoot t.poly:=
 AdjoinRoot.mk t.poly (extractedQuotientRep t a)
theorem extractQuotientI_cast (t:EvalTree)(a:AdjoinRoot t.poly):extractQuotientI t (quotientCastQ t a)=a:=by
 rw [extractQuotientI,extractedQuotientRep_cast,quotientRep_exact]
def extractPortI {I:Type*}(t:EvalTree)(p:Port I (AdjoinRoot (selectorPolyQ t))):Port I (AdjoinRoot t.poly):=
 ⟨extractQuotientI t p.num,p.den⟩
theorem extractPort_cast {I:Type*}(t:EvalTree)(p:Port I (AdjoinRoot t.poly)):
 extractPortI t (portMap (quotientCastQ t) p)=p:=by
 cases p
 simp [extractPortI,portMap,extractQuotientI_cast]
def extractFourI (t:EvalTree)(p:FourLowerPorts (AdjoinRoot (selectorPolyQ t))):FourLowerPorts (AdjoinRoot t.poly):=
 ⟨extractPortI t∘p.x,extractPortI t∘p.y,extractPortI t∘p.z,extractPortI t∘p.E⟩
theorem extractFour_cast (t:EvalTree)(p:FourLowerPorts (AdjoinRoot t.poly)):
 extractFourI t (portFourMap (quotientCastQ t) p)=p:=by
 cases p
 simp [extractFourI,portFourMap,Function.comp_def,extractPort_cast]
def extractStartI (t:EvalTree)(s:Start (AdjoinRoot (selectorPolyQ t))):Start (AdjoinRoot t.poly):=
 ⟨extractQuotientI t∘s.raw,extractQuotientI t s.q,extractQuotientI t s.b,extractQuotientI t s.bU,extractQuotientI t s.bI,extractQuotientI t s.eU,extractQuotientI t s.eI,extractFourI t s.pts⟩
theorem extractStart_cast (t:EvalTree)(s:Start (AdjoinRoot t.poly)):
 extractStartI t (mapStart (quotientCastQ t) s)=s:=by
 cases s
 simp [extractStartI,mapStart,Function.comp_def,extractQuotientI_cast,extractFour_cast]
theorem actualStartupAST_extract (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):
 extractStartI t (actualStartupAST t zero v)=startupQuotientI t zero v:=by
 rw [actualStartupAST_integer_quotient,extractStart_cast]
#print axioms extractedQuotientRep_cast
#print axioms actualStartupAST_extract
end
end AtlasD6SourceMultiCRT



