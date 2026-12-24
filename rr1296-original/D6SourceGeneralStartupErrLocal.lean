import D6SourceGeneralStartupLocal
import D6SourceGeneralLabelProjectionLocal
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality D6FormalActualPorts
variable {A:Type*}[CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell (Fin 364) A
local notation "PA" => Port (Fin 364) A
theorem sourceGeneralStartupE_local {S:Fin 364→Prop}{u i q eu ei:(Fin 364→A)→C0}(hu:CellLocal S u)(hi:CellLocal S i)(hq:CellLocal S q)(heu:CellLocal S eu)(hei:CellLocal S ei) (m r:Nat)(exp:Fin 9→Nat)(T:LabelBasis r){a:(Fin 364→A)→Fin 24→PA}(ha:∀j,Local S (fun d=>a d j))(k:Fin (3*r+10)):
 Local S (fun d=>sourceGeneralStartupE m r exp T d (u d) (i d) (q d) (eu d) (ei d) (a d) k):=by
 have hn (j:Nat):KxLocal S (fun d=>sourceGeneralNcoeff r T d (u d) (i d) (q d) (eu d) (ei d) (a d) j):=by
   unfold sourceGeneralNcoeff
   exact localAtom_asKx ((sourceNormGeneral_local hu hi hq heu hei r T ha).2 j)
 unfold sourceGeneralStartupE
 split
 · apply localCell_port
   apply (sourceDV_local hu hi hq heu hei (D:=fun d j=>sourceGeneralHcoeff exp d (u d) (i d) (q d) (eu d) (ei d) j) (T:=fun d j=>sourceGeneralNcoeff r T d (u d) (i d) (q d) (eu d) (ei d) (a d) j) _ hn m 28 k.val).2
   intro j
   unfold sourceGeneralHcoeff
   exact localAtom_asKx ((sourceHGeneral_local hu hi hq heu hei exp).2 j)
 · split
   · exact const_local S 0
   · exact localCell_port (hn k.val).2
#print axioms sourceGeneralStartupE_local
end AtlasD6SourceCell
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6PortLocality AtlasD6FourDLocality AtlasD6InitialHLocality AtlasD6SourceLabel AtlasD6UniversalStart AtlasD6UniversalBank
open D6FormalActualPorts D6Tag1PhysicalOrchestration GammaActualAllFixedNat
noncomputable section
theorem labelStageErr_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin (3*labelRank x+10)):
 Local Early (fun d=>(labelStage0 s x T L d).err k):=by
 unfold labelStage0 sourceGeneralStage
 exact sourceGeneralStartupE_local (port_to_localCell (u_local _ _ _ _)) (port_to_localCell (AtlasD6SourceCell.i_local _ _ _ _)) (localCell_plain Early _) (port_to_localCell (euPort_local _ _ _ _ _)) (port_to_localCell (eiPort_local _ _ _ _ _)) _ _ _ _ (labelAA_local s x T L hX hY hZ) k
#print axioms labelStageErr_local
end
end AtlasD6SourceLabel