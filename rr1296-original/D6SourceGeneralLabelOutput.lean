import D6SourceGeneralLabelBank
import D6SourceUpperDirect
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6SourceUniversal AtlasD6SourceExactAudit AtlasD6PortMap AtlasD6PortOpsMap AtlasD6StageMap AtlasD6UniversalStage AtlasD6LateDMap AtlasD6FinalNormalMap AtlasD6ActualFinalPoly AtlasD6ActualIntOutput D6FormalActualPorts D6Tag1ActualUpperPorts D6ActualVmat D6Tag1PhysicalOrchestration GammaActualAllFixedNat D6LiteralTapes D6PhysicalActualELiteral Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
variable (s:Start A)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
local notation "PA" => Port (Fin 364) A
noncomputable section
def labelS1 (d:Fin 364→A):=physicalFibreGeneral d s.raw 0 (labelStage0 s x T L d) (labelA s x T L d) (labelB s x T L d) (labelC s x T L d) (labelFibre s x T L d 0)
def labelS2 (d:Fin 364→A):=physicalFibreGeneral d s.raw 1 (labelS1 s x T L d) (labelA s x T L d) (labelB s x T L d) (labelC s x T L d) (labelFibre s x T L d 1)
def labelS3 (d:Fin 364→A):=physicalFibreGeneral d s.raw 2 (labelS2 s x T L d) (labelA s x T L d) (labelB s x T L d) (labelC s x T L d) (labelFibre s x T L d 2)
def labelFold (d:Fin 364→A):=physicalFibreGeneral d s.raw 3 (labelS3 s x T L d) (labelA s x T L d) (labelB s x T L d) (labelC s x T L d) (labelFibre s x T L d 3)
lemma labelFold_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):
 stageMap f (labelFold s x T L d)=labelFold (mapStart f s) x T L (f∘d):=by
 unfold labelFold labelS3 labelS2 labelS1
 rw [physicalFibreGeneral_map,physicalFibreGeneral_map,physicalFibreGeneral_map,physicalFibreGeneral_map,labelStage0_map s x T L f hf,labelA_map s x T L f hf,labelB_map s x T L f hf,labelC_map s x T L f hf]
 rw [labelFibre_map s x T L f d 0,labelFibre_map s x T L f d 1,labelFibre_map s x T L f d 2,labelFibre_map s x T L f d 3]
 rfl
def labelFoldG (d:Fin 364→A)(j:Fin 10):PA:=(labelFold s x T L d).G (Fin.cast (by decide) j)
lemma labelFoldG_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):
 portMap f∘labelFoldG s x T L d=labelFoldG (mapStart f s) x T L (f∘d):=by
 funext j
 exact congrFun (congrArg Stage.G (labelFold_map s x T L f hf d)) (Fin.cast (by decide) j)
def labelLateD (d:Fin 364→A)(negate:Bool):=lateDD d s.raw s.q (labelFoldG s x T L d) negate
def labelLateY (d:Fin 364→A)(negate:Bool):=lateYGeneral d s.raw s.q (labelFoldG s x T L d) negate (labelRank x) (labelA s x T L d) (labelB s x T L d) (labelC s x T L d)
def labelLateE (d:Fin 364→A)(negate:Bool):=lateEGeneral d s.raw s.q (labelFoldG s x T L d) negate (labelRank x) (labelA s x T L d) (labelB s x T L d) (labelC s x T L d) (labelFold s x T L d).H (labelFold s x T L d).err
lemma labelLateD_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A)(negate:Bool):
 portMap f∘labelLateD s x T L d negate=labelLateD (mapStart f s) x T L (f∘d) negate:=by
 unfold labelLateD
 rw [lateDD_map,labelFoldG_map s x T L f hf]
 rfl
lemma labelLateY_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A)(negate:Bool):
 portMap f∘labelLateY s x T L d negate=labelLateY (mapStart f s) x T L (f∘d) negate:=by
 unfold labelLateY
 rw [lateYGeneral_map,labelA_map s x T L f hf,labelB_map s x T L f hf,labelC_map s x T L f hf,labelFoldG_map s x T L f hf]
 rfl
lemma labelLateE_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A)(negate:Bool):
 portMap f∘labelLateE s x T L d negate=labelLateE (mapStart f s) x T L (f∘d) negate:=by
 unfold labelLateE
 rw [lateEGeneral_map,labelA_map s x T L f hf,labelB_map s x T L f hf,labelC_map s x T L f hf,labelFoldG_map s x T L f hf]
 rw [show portMap f∘(labelFold s x T L d).H=(labelFold (mapStart f s) x T L (f∘d)).H from congrArg Stage.H (labelFold_map s x T L f hf d)]
 rw [show portMap f∘(labelFold s x T L d).err=(labelFold (mapStart f s) x T L (f∘d)).err from congrArg Stage.err (labelFold_map s x T L f hf d)]
 rfl
def labelOut (negate sg:Bool)(k:Nat):=
 let d:=labelBank s x T L
 outDirect d s.raw (sourceUpperDirect negate sg k d s.raw s.q (labelLateD s x T L d negate) (labelLateY s x T L d negate) (labelLateE s x T L d negate))
theorem labelOut_map (f:A→+*B)(hf:ScalarReflect f)(negate sg:Bool)(k:Nat):
 tupleMap f (labelOut s x T L negate sg k)=labelOut (mapStart f s) x T L negate sg k:=by
 unfold labelOut
 rw [outDirect_map,sourceUpperDirect_map,labelLateD_map s x T L f hf,labelLateY_map s x T L f hf,labelLateE_map s x T L f hf,labelBank_map s x T L f hf]
 rfl
#print axioms labelFold_map
#print axioms labelOut_map
end
end AtlasD6SourceLabel
