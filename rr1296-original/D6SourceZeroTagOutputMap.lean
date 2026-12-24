import D6SourceZeroTagBank
import D6SourceGeneralLabelOutput
import D6SourceUpperDirect
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6SourceUniversal AtlasD6SourceExactAudit AtlasD6PortMap AtlasD6PortOpsMap AtlasD6StageMap AtlasD6UniversalStage AtlasD6LateDMap AtlasD6FinalNormalMap AtlasD6ActualFinalPoly AtlasD6ActualIntOutput D6FormalActualPorts D6Tag1ActualUpperPorts D6ActualVmat D6Tag1PhysicalOrchestration GammaActualAllFixedNat D6LiteralTapes D6PhysicalActualELiteral Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
variable (s:Start A)
local notation "PA" => Port (Fin 364) A
noncomputable section
lemma zeroStage0_map (f:A→+*B)(d:Fin 364→A):
 stageMap f (zeroStage0 s d)=zeroStage0 (mapStart f s) (f∘d):=by
 unfold zeroStage0 zeroStartup stageMap
 congr 1
 · funext j;change portMap f (pConst (1:A))=pConst (1:B);rw [const_map,map_one]
 · exact zeroG0_map s f d
 · funext j;change portMap f (pConst (0:A))=pConst (0:B);rw [const_map,map_zero]
lemma zeroFold_map (f:A→+*B)(d:Fin 364→A):
 stageMap f (zeroFold s d)=zeroFold (mapStart f s) (f∘d):=by
 unfold zeroFold zeroS3 zeroS2 zeroS1
 rw [physicalFibreGeneral_map,physicalFibreGeneral_map,physicalFibreGeneral_map,physicalFibreGeneral_map,zeroStage0_map s f,zeroA_map s f,zeroB_map s f,zeroC_map s f]
 rw [zeroFibre_map s f d 0,zeroFibre_map s f d 1,zeroFibre_map s f d 2,zeroFibre_map s f d 3]
 rfl
lemma zeroFoldG_map (f:A→+*B)(d:Fin 364→A):
 portMap f∘zeroFoldG s d=zeroFoldG (mapStart f s) (f∘d):=by
 funext j
 exact congrFun (congrArg Stage.G (zeroFold_map s f d)) (Fin.cast (by decide) j)
lemma zeroLateD_map (f:A→+*B)(d:Fin 364→A)(negate:Bool):
 portMap f∘zeroLateD s d negate=zeroLateD (mapStart f s) (f∘d) negate:=by
 unfold zeroLateD
 rw [lateDD_map,zeroFoldG_map s f]
 rfl
lemma zeroLateY_map (f:A→+*B)(d:Fin 364→A)(negate:Bool):
 portMap f∘zeroLateY s d negate=zeroLateY (mapStart f s) (f∘d) negate:=by
 unfold zeroLateY
 rw [lateYGeneral_map,zeroA_map s f,zeroB_map s f,zeroC_map s f,zeroFoldG_map s f]
 rfl
lemma zeroLateE_map (f:A→+*B)(d:Fin 364→A)(negate:Bool):
 portMap f∘zeroLateE s d negate=zeroLateE (mapStart f s) (f∘d) negate:=by
 unfold zeroLateE
 rw [lateEGeneral_map,zeroA_map s f,zeroB_map s f,zeroC_map s f,zeroFoldG_map s f]
 rw [show portMap f∘(zeroFold s d).H=(zeroFold (mapStart f s) (f∘d)).H from congrArg Stage.H (zeroFold_map s f d)]
 rw [show portMap f∘(zeroFold s d).err=(zeroFold (mapStart f s) (f∘d)).err from congrArg Stage.err (zeroFold_map s f d)]
 rfl
def zeroOut (negate sg:Bool)(k:Nat):=
 let d:=zeroBank s
 outDirect d s.raw (sourceUpperDirect negate sg k d s.raw s.q (zeroLateD s d negate) (zeroLateY s d negate) (zeroLateE s d negate))
theorem zeroOut_map (f:A→+*B)(negate sg:Bool)(k:Nat):
 tupleMap f (zeroOut s negate sg k)=zeroOut (mapStart f s) negate sg k:=by
 unfold zeroOut
 rw [outDirect_map,sourceUpperDirect_map,zeroLateD_map s f,zeroLateY_map s f,zeroLateE_map s f,zeroBank_map s f]
 rfl
#print axioms zeroFold_map
#print axioms zeroOut_map
end
end AtlasD6SourceLabel

