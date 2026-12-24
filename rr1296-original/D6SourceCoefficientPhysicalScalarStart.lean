import D6SourceCoefficientPhysicalStartupScalars
import D6SourceCoefficientScalarCachedAtlas75
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasD6ActualStartupValues AtlasD6UniversalStart AtlasD6PortMap AtlasD6FourMap AtlasD6SourceLabel AtlasD6CoefficientActual
open AtlasD6PolyQ AtlasD6PolyCof D6RationalStartupAST D6FormalActualPorts D6Tag1ActualUpperPorts GammaActualRawAST.Cof137 D6Tag1CofactorPoint
noncomputable section
def source137Scalar (v:Fin 364→ℤ):AtlasD6GenericStart.P→+*ℚ:=(ev v).comp liftP
def startupFromScalars (v:Fin 364→ℤ)(s:StartupScalars ℚ):Start ℚ:=
 let raw:=rawQ v
 ⟨raw,s.q,s.b,s.bU,s.bI,s.eU,s.eI,raw364CofactorPoints raw s.cof⟩
def fastStartupScalarQ (v:Fin 364→ℤ):Start ℚ:=startupFromScalars v (fastStartupScalars (source137Scalar v))
attribute [local irreducible] qAST bAST bUAST bIAST euAST eiAST cofAST fastStartupScalars
theorem startupScalar_points (v:Fin 364→ℤ):
 portFourMap (ev v) pointsP=
 raw364CofactorPoints (rawQ v) (cofAST (source137Scalar v)):=by
 let f:=ev v
 have hc:mapCofs f cofP=cofAST (source137Scalar v):=by
   change mapCofs f (mapCofs liftP pCofs)=_
   exact cof_map (source137Scalar v)
 have hr:f∘raw137Of364 rawP=raw137Of364 (rawQ v):=by
   funext j
   exact congrFun (evalRaw v) _
 have h:=point_map f (raw137Of364 rawP) cofP
 dsimp only at h
 rw [hr,hc] at h
 change portFourMap f (cofactorFourPorts (raw137Of364 rawP) cofP)=cofactorFourPorts (raw137Of364 (rawQ v)) (cofAST (source137Scalar v))
 generalize hl:cofactorFourPorts (raw137Of364 rawP) cofP=A at *
 generalize hr':cofactorFourPorts (raw137Of364 (rawQ v)) (cofAST (source137Scalar v))=B at *
 cases A;cases B
 simp only [portFourMap,FourLowerPorts.mk.injEq]
 exact ⟨funext h.1,funext h.2.1,funext h.2.2.1,funext h.2.2.2⟩
theorem fastStartupScalarQ_eq (v:Fin 364→ℤ):fastStartupScalarQ v=labelStartQ v:=by
 rw [←evalStart]
 unfold fastStartupScalarQ startupFromScalars labelStartP mapStart
 rw [fastStartupScalars_eq]
 unfold originalStartupScalars
 simp only [evalRaw,startupScalar_points]
 change Start.mk _ (qAST (source137Scalar v)) (bAST (source137Scalar v)) (bUAST (source137Scalar v)) (bIAST (source137Scalar v)) (euAST (source137Scalar v)) (eiAST (source137Scalar v)) _=_
 rw [←q_map,←b_map,←bu_map,←bi_map,←eu_map,←ei_map]
 rfl
def fastScalarPrefixCore (u:Fin 137→ℤ):Start ℤ:=
 extractScalarStart (fastStartupScalarQ (padPrefix u))
theorem fastScalarPrefixCore_eq (u:Fin 137→ℤ):fastScalarPrefixCore u=scalarPrefixCore u:=by
 unfold fastScalarPrefixCore scalarPrefixCore
 rw [fastStartupScalarQ_eq]
#print axioms startupScalar_points
#print axioms fastStartupScalarQ_eq
#print axioms fastScalarPrefixCore_eq
end
end AtlasD6SourceMultiCRT
