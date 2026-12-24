import D6SourceCoefficientStartupCofAST
import D6SourceCoefficientActualQuotientQAST
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PolyEmbed364 AtlasD6UniversalStart AtlasD6PolyPoints364 AtlasD6SourceLabel AtlasD6PolyQ AtlasD6PolyCof AtlasD6PortMap AtlasD6FourMap D6RationalStartupAST
open GammaActualRawAST.Cof137 D6Tag1ActualUpperPorts D6Tag1CofactorPoint AtlasD6ActualLowerSession
noncomputable section
def startupASTRaw (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):Fin 364→AdjoinRoot (selectorPolyQ t):=
 fun i=>AdjoinRoot.mk (selectorPolyQ t) ((paddedSelectorLine zero v i).map (Int.castRingHom ℚ))
theorem startupASTRaw_eq (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):
 quotientSubstQ t zero v∘rawP=startupASTRaw t zero v:=by
 funext i
 simp [quotientSubstQ,rawP,startupASTRaw]
def actualStartupAST (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):Start (AdjoinRoot (selectorPolyQ t)):=
 let f:=source137Quotient t zero v
 let r:=startupASTRaw t zero v
 ⟨r,qAST f,bAST f,bUAST f,bIAST f,euAST f,eiAST f,raw364CofactorPoints r (cofAST f)⟩
attribute [local irreducible] qAST bAST bUAST bIAST euAST eiAST cofAST
theorem actualStartupAST_points (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):
 portFourMap (quotientSubstQ t zero v) pointsP=
 raw364CofactorPoints (startupASTRaw t zero v) (cofAST (source137Quotient t zero v)):=by
 let f:=quotientSubstQ t zero v
 have hc:mapCofs f cofP=cofAST (source137Quotient t zero v):=by
   change mapCofs f (mapCofs liftP pCofs)=_
   exact cof_map (source137Quotient t zero v)
 have hr:f∘raw137Of364 rawP=raw137Of364 (startupASTRaw t zero v):=by
   funext j; exact congrFun (startupASTRaw_eq t zero v) _
 have h:=point_map f (raw137Of364 rawP) cofP
 dsimp only at h
 rw [hr,hc] at h
 change portFourMap f (cofactorFourPorts (raw137Of364 rawP) cofP)=cofactorFourPorts (raw137Of364 (startupASTRaw t zero v)) (cofAST (source137Quotient t zero v))
 generalize hl:cofactorFourPorts (raw137Of364 rawP) cofP=A at *
 generalize hr':cofactorFourPorts (raw137Of364 (startupASTRaw t zero v)) (cofAST (source137Quotient t zero v))=B at *
 cases A;cases B
 simp only [portFourMap,FourLowerPorts.mk.injEq]
 exact ⟨funext h.1,funext h.2.1,funext h.2.2.1,funext h.2.2.2⟩
theorem actualStartupAST_eq (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):
 actualStartupAST t zero v=startupQuotientQ t zero v:=by
 unfold actualStartupAST startupQuotientQ labelStartP mapStart
 simp only [startupASTRaw_eq,actualStartupAST_points]
 change Start.mk _ (qAST (source137Quotient t zero v)) (bAST (source137Quotient t zero v)) (bUAST (source137Quotient t zero v)) (bIAST (source137Quotient t zero v)) (euAST (source137Quotient t zero v)) (eiAST (source137Quotient t zero v)) _=_
 rw [←q_map,←b_map,←bu_map,←bi_map,←eu_map,←ei_map]
 rfl
theorem actualStartupAST_integer_quotient (t:EvalTree)(zero:Bool)(v:Fin 364→ℤ):
 actualStartupAST t zero v=mapStart (quotientCastQ t) (startupQuotientI t zero v):=by
 rw [actualStartupAST_eq,startupQuotient_cast]
#print axioms actualStartupAST_points
#print axioms actualStartupAST_eq
#print axioms actualStartupAST_integer_quotient
end
end AtlasD6SourceMultiCRT

