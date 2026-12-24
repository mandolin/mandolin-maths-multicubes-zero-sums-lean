import D6SourceFourVAllLocal
import D6SourceGeneralLabelULocal
import D6SourceGeneralStartupErrLocal
import D6SourceFibreLocal
import D6SourceGeneralLabelFibreSpecs
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6PortLocality AtlasD6FourDLocality AtlasD6FourZLocality AtlasD6UniversalStart AtlasD6UniversalBank
open D6FormalActualPorts D6Tag1PhysicalOrchestration D6Tag1ActualUpperPorts D6ActualVmat GammaActualAllFixedNat
noncomputable section
def Mid (i:Fin 364):Prop:=i.val<215
lemma local_widen {S T:Fin 364→Prop}{f:(Fin 364→ℚ)→Port (Fin 364) ℚ}(h:Local S f)(hi:∀i,S i→T i):Local T f:=
 ⟨fun d i hn=>h.1 d i (fun hs=>hn (hi i hs)),fun d e hde=>h.2 d e (fun i hs=>hde i (hi i hs))⟩
lemma earlyMid {f:(Fin 364→ℚ)→Port (Fin 364) ℚ}(h:Local Early f):Local Mid f:=local_widen h (fun i hi=>by unfold Early at hi;unfold Mid;omega)
lemma labelFibre_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(hE:∀j,DenSupport Early (s.pts.E j))(j:Fin 4):
 TapeLocal Mid (fun d=>(labelFibre s x T L d j).D) ∧ TapeLocal Mid (fun d=>(labelFibre s x T L d j).u) ∧ TapeLocal Mid (fun d=>(labelFibre s x T L d j).z) ∧ TapeLocal Mid (fun d=>(labelFibre s x T L d j).v):=by
 refine ⟨fun k=>?_,fun k=>?_,fun k=>?_,fun k=>?_⟩
 · exact earlyMid (fourD_local s.raw s.q s.pts hY hZ j (Fin.cast (by have:=width_pos_tag1 j;omega) k))
 · exact earlyMid (labelU_local s x T L hX hY hZ j (Fin.cast (by have:=width_pos_tag1 j;omega) k))
 · exact earlyMid (fourZ_local s.raw s.q s.pts hX hY hZ j (Fin.cast (by have:=width_pos_tag1 j;omega) k))
 · exact earlyMid (fourV_local s.raw s.q s.pts hX hY hZ hE j (Fin.cast (by have:=width_pos_tag1 j;omega) k))
variable (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
variable (hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(hE:∀j,DenSupport Early (s.pts.E j))
include hX hY hZ hE
theorem labelFold_local :
 TapeLocal Mid (fun d=>(labelFold s x T L d).H) ∧ TapeLocal Mid (fun d=>(labelFold s x T L d).G) ∧ TapeLocal Mid (fun d=>(labelFold s x T L d).err):=by
 have hA:TapeLocal Mid (labelA s x T L):=fun k=>earlyMid (labelPort_local s x T L hX hY hZ _)
 have hB:TapeLocal Mid (labelB s x T L):=fun k=>earlyMid (labelPort_local s x T L hX hY hZ _)
 have hC:TapeLocal Mid (labelC s x T L):=fun k=>earlyMid (labelPort_local s x T L hX hY hZ _)
 have hH:TapeLocal Mid (fun d=>(labelStage0 s x T L d).H):=fun k=>earlyMid (labelH0_local s x T L k)
 have hG:TapeLocal Mid (fun d=>(labelStage0 s x T L d).G):=fun k=>earlyMid (labelG0_local s x T L hX hY hZ k)
 have hr:TapeLocal Mid (fun d=>(labelStage0 s x T L d).err):=fun k=>earlyMid (labelStageErr_local s x T L hX hY hZ k)
 obtain ⟨hd0,hu0,hz0,hv0⟩:=labelFibre_local s x T L hX hY hZ hE 0
 obtain ⟨hd1,hu1,hz1,hv1⟩:=labelFibre_local s x T L hX hY hZ hE 1
 obtain ⟨hd2,hu2,hz2,hv2⟩:=labelFibre_local s x T L hX hY hZ hE 2
 obtain ⟨hd3,hu3,hz3,hv3⟩:=labelFibre_local s x T L hX hY hZ hE 3
 have hs1:=physicalFibreGeneral_local s.raw 0 (by unfold Mid;decide:Mid (supportRead 0)) hH hG hr hA hB hC hd0 hu0 hz0 hv0
 have hs2:=physicalFibreGeneral_local s.raw 1 (by unfold Mid;decide:Mid (supportRead 1)) hs1.1 hs1.2.1 hs1.2.2 hA hB hC hd1 hu1 hz1 hv1
 have hs3:=physicalFibreGeneral_local s.raw 2 (by unfold Mid;decide:Mid (supportRead 2)) hs2.1 hs2.2.1 hs2.2.2 hA hB hC hd2 hu2 hz2 hv2
 exact physicalFibreGeneral_local s.raw 3 (by unfold Mid;decide:Mid (supportRead 3)) hs3.1 hs3.2.1 hs3.2.2 hA hB hC hd3 hu3 hz3 hv3
#print axioms labelFold_local
end
end AtlasD6SourceLabel