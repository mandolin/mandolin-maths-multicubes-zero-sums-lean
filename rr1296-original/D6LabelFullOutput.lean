import D6WeightedOutput
import D6WeightedLabelActualClear
set_option linter.all false
namespace AtlasD6LabelFullOutput
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral
open AtlasD6LabelActualStage AtlasD6LabelActualMap AtlasD6LabelLateMap AtlasD6LabelRootBank AtlasD6LabelRootSupport AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6GenericLabelPacks AtlasD6GenericLabelBasis AtlasD6GenericLabelYE AtlasD6WeightedOutput AtlasD6LateDMap AtlasD6PortMap AtlasD6StageMap AtlasD6UpperPhysicalMap AtlasD6FinalNormalMap GammaActualAllFixedNat
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
noncomputable section
variable (x:Tag)(C:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(s:Start A)
def lD (negate:Bool)(d:Fin 364→A):Fin 10→PA:=
 lateDD d s.raw s.q (lG4 x C s d) negate
def lY (negate:Bool)(d:Fin 364→A):Fin 9→PA:=
 label_lateY x.n d s.raw s.q (lG4 x C s d) negate (lA x C s d) (lB x C s d) (lC x C s d)
def lE (negate:Bool)(d:Fin 364→A):Fin 9→PA:=
 label_lateE x.n d s.raw s.q (lG4 x C s d) negate (lA x C s d) (lB x C s d) (lC x C s d) (lS4 x C s d).H (lS4 x C s d).err
lemma lG_map (f:A→+*B)(d:Fin 364→A):
 portMap f∘(lS4 x C s d).G=(lS4 x C (mapStart f s) (f∘d)).G:=congrArg Stage.G (lS4_map x C s f d)
lemma lH_map (f:A→+*B)(d:Fin 364→A):
 portMap f∘(lS4 x C s d).H=(lS4 x C (mapStart f s) (f∘d)).H:=congrArg Stage.H (lS4_map x C s f d)
lemma lErr_map (f:A→+*B)(d:Fin 364→A):
 portMap f∘(lS4 x C s d).err=(lS4 x C (mapStart f s) (f∘d)).err:=congrArg Stage.err (lS4_map x C s f d)
lemma lD_map (negate:Bool)(f:A→+*B)(d:Fin 364→A):
 portMap f∘lD x C s negate d=lD x C (mapStart f s) negate (f∘d):=by
 unfold lD
 rw [lateDD_map,lG4_map];rfl
lemma lY_map (negate:Bool)(f:A→+*B)(d:Fin 364→A):
 portMap f∘lY x C s negate d=lY x C (mapStart f s) negate (f∘d):=by
 unfold lY
 rw [labelLateY_map,lG4_map,lA_map,lB_map,lC_map];rfl
lemma lE_map (negate:Bool)(f:A→+*B)(d:Fin 364→A):
 portMap f∘lE x C s negate d=lE x C (mapStart f s) negate (f∘d):=by
 unfold lE
 rw [labelLateE_map,lG4_map,lA_map,lB_map,lC_map,lH_map,lErr_map];rfl
def lOut (negate sg:Bool)(k:Nat):A×A×A×A×A:=
 let d:=lbank x C s
 let o:=weightDirect negate sg k d s.raw s.q (lD x C s negate d) (lY x C s negate d) (lE x C s negate d)
 weightOutDirect d s.raw o (k+1)
theorem lOut_map (negate sg:Bool)(k:Nat)(f:A→+*B):
 tupleMap f (lOut x C s negate sg k)=lOut x C (mapStart f s) negate sg k:=by
 unfold lOut
 rw [weightOutDirect_map,weightDirect_map,lD_map,lY_map,lE_map,lbank_map]
 rfl
#print axioms lOut_map
end
end AtlasD6LabelFullOutput