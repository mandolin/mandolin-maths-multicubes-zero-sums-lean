import D6LabelPacked
import D6LabelStageMap
set_option linter.all false
namespace AtlasD6LabelActualStage
open Polynomial Matrix D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6ActualVmat D6LiteralTapes
open GammaActualFixedStartJoined D6PhysicalQuotient AtlasD6LabelPacked AtlasD6LabelRootSupport AtlasD6LabelRootBank AtlasD6UniversalStart AtlasD6GenericActualStart AtlasD6GenericLabelFold AtlasD6GenericLabelPacks AtlasD6LabelStageMap AtlasD6StageMap AtlasD6LabelHNMaps AtlasD6PortMap AtlasD6PortOpsMap AtlasD6KxMap AtlasD6FourMap AtlasD6FourZMap AtlasD6FourVMap AtlasD6LabelMaps GammaActualAllFixedNat
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
noncomputable section
variable (x:Tag)(C:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(s:Start A)
def lF (d:Fin 364→A)(j:Fin 4):RawFibre A (width j-1):=
 labelPackedFibre x.n C d s.raw s.q s.pts (lu s d) (li s d) j
def lS0 (d:Fin 364→A):=label_stage0 x.n C x d (lu s d) (li s d) (pConst s.q) (leu s d) (lei s d) (lAA x C s d) (3*flag x.b1)
def lS1 (d:Fin 364→A):=labelStep d s.raw 0 (lS0 x C s d) (lA x C s d) (lB x C s d) (lC x C s d) (lF x C s d 0)
def lS2 (d:Fin 364→A):=labelStep d s.raw 1 (lS1 x C s d) (lA x C s d) (lB x C s d) (lC x C s d) (lF x C s d 1)
def lS3 (d:Fin 364→A):=labelStep d s.raw 2 (lS2 x C s d) (lA x C s d) (lB x C s d) (lC x C s d) (lF x C s d 2)
def lS4 (d:Fin 364→A):=labelStep d s.raw 3 (lS3 x C s d) (lA x C s d) (lB x C s d) (lC x C s d) (lF x C s d 3)
theorem lS0H (d:Fin 364→A):(lS0 x C s d).H=lh0 x s d:=rfl
theorem lS0G (d:Fin 364→A):(lS0 x C s d).G=lG0 x C s d:=rfl
theorem lFD (d:Fin 364→A)(j:Fin 4):
 (lF x C s d j).D=(fun k=>dX s d j (Fin.cast (by have:=width_pos_tag1 j;omega) k)):=rfl
lemma stepH (d raw:Fin 364→A)(j:Fin 4){n h l m na nb nc:Nat}(st:Stage A h l m)(a:Fin na→PA)(b:Fin nb→PA)(c:Fin nc→PA)(f:RawFibre A n):
 (labelStep d raw j st a b c f).H=removeH d st.H f.D:=rfl
lemma stepG (d raw:Fin 364→A)(j:Fin 4){n h l m na nb nc:Nat}(st:Stage A h l m)(a:Fin na→PA)(b:Fin nb→PA)(c:Fin nc→PA)(f:RawFibre A n):
 (labelStep d raw j st a b c f).G=quotTape d (n:=n+1) (padded (List.ofFn f.D)) st.G:=rfl
theorem lS1H (d:Fin 364→A):(lS1 x C s d).H=lh1 x s d:=by unfold lS1;rw [stepH,lS0H];rfl
theorem lS2H (d:Fin 364→A):(lS2 x C s d).H=lh2 x s d:=by unfold lS2;rw [stepH,lS1H];rfl
theorem lS3H (d:Fin 364→A):(lS3 x C s d).H=lh3 x s d:=by unfold lS3;rw [stepH,lS2H];rfl
theorem lS1G (d:Fin 364→A):(lS1 x C s d).G=lG1 x C s d:=by unfold lS1;rw [stepG,lS0G];rfl
theorem lS2G (d:Fin 364→A):(lS2 x C s d).G=lG2 x C s d:=by unfold lS2;rw [stepG,lS1G];rfl
theorem lS3G (d:Fin 364→A):(lS3 x C s d).G=lG3 x C s d:=by unfold lS3;rw [stepG,lS2G];rfl
theorem lS4G (d:Fin 364→A):(lS4 x C s d).G=lG4 x C s d:=by unfold lS4;rw [stepG,lS3G];rfl
#print axioms lS3H
#print axioms lS4G
end
end AtlasD6LabelActualStage