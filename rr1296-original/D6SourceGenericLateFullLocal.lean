import D6SourceGenericLateTapeLocal
import D6SourceGeneralLabelFoldLocal
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6PrimitiveLocality AtlasD6FoldHLocality AtlasD6SupportLocality D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6PhysicalComp36 D6PhysicalProjectionCenters D6PhysicalProjectionZ D6LiteralAdjMV
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
theorem lateEGeneral_local {S:Fin 364→Prop}{r l m:Nat}(raw:Fin 364→A)(q:A)(h215:S 215)(h217:S 217)(h228:S 228)(h230:S 230)(h241:S 241)(h252:S 252){G:(Fin 364→A)→Fin 10→PT}{a:(Fin 364→A)→Fin (r+4)→PT}{b:(Fin 364→A)→Fin (r+2)→PT}{c:(Fin 364→A)→Fin r→PT}{H:(Fin 364→A)→Fin l→PT}{err:(Fin 364→A)→Fin m→PT}(hG:TapeLocal S G)(ha:TapeLocal S a)(hb:TapeLocal S b)(hc:TapeLocal S c)(hh:TapeLocal S H)(he:TapeLocal S err)(p:Bool):
 TapeLocal S (fun d=>lateEGeneral d raw q (G d) p r (a d) (b d) (c d) (H d) (err d)):=by
 have hD:=D0Tape_local raw q h215 h217 hG
 have hZ:=lateZGeneral_local raw q h215 h217 h228 h230 hG ha hb hc
 have hEZ:=stageEZGeneral_local raw q h215 h217 h228 h230 hG ha hb hc hh he
 have hp:Local S (fun _=>phasePort p):=const_local S (intPhase p:A)
 have hH:=h215_local raw h215 hG
 have ht:=tau215_local raw h215 hG
 have hd:=rescaleD_local hp hH hD
 have hy:=rescaleZ_local hp hH hZ
 have hDf:TapeLocal S (fun d=>lateDf d raw q (G d) p):=by
   intro k
   unfold lateDf monic9Tape
   by_cases hk:k.val<9
   · simp only [hk,dif_pos];exact hd _
   · simp only [hk,dif_neg];exact const_local S 1
 have hDD:=lateDD_local raw q h215 h217 h241 hG p
 have hef:=EfTape_local q (padded_local _ hD) (padded_local _ hDf) hD hZ hEZ hp hH (jTape_local q ht 18) (jTape_local q ht 5) (peTape_local S p)
 have hx:TapeLocal S (fun d k=>(centerD d raw q k (rescaleD d (phasePort p) (h215Tape d raw (G d)) (D0Tape d raw q (G d)) k)).2):=fun k=>(center_local 241 h241 _ _ _ _ _ (hd k)).2
 have hv:TapeLocal S (fun d k=>(centerY d raw q k (rescaleZ d (phasePort p) (h215Tape d raw (G d)) (lateZGeneral d raw q (G d) r (a d) (b d) (c d)) k)).2):=fun k=>(center_local 252 h252 _ _ _ _ _ (hy k)).2
 exact EfinalTape_local q (padded_local _ hDf) (padded_local _ hDD) hy hef hx hv (peTape_local S p)
#print axioms lateEGeneral_local
end AtlasD6SourceCell
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6PortLocality AtlasD6FourDLocality AtlasD6UniversalStart AtlasD6UniversalBank
open D6FormalActualPorts D6Tag1PhysicalOrchestration D6Tag1ActualUpperPorts GammaActualAllFixedNat
noncomputable section
def LowerActive (i:Fin 364):Prop:=i.val<263
lemma midLower {f:(Fin 364→ℚ)→Port (Fin 364) ℚ}(h:Local Mid f):Local LowerActive f:=local_widen h (fun i hi=>by unfold Mid at hi;unfold LowerActive;omega)
theorem labelLate_local_bank (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(hE:∀j,DenSupport Early (s.pts.E j))(p:Bool):
 TapeLocal LowerActive (fun d=>labelLateD s x T L d p) ∧ TapeLocal LowerActive (fun d=>labelLateY s x T L d p) ∧ TapeLocal LowerActive (fun d=>labelLateE s x T L d p):=by
 obtain ⟨hH,hG,herr⟩:=labelFold_local s x T L hX hY hZ hE
 have hg:TapeLocal LowerActive (labelFoldG s x T L):=fun k=>midLower (hG _)
 have ha:TapeLocal LowerActive (labelA s x T L):=fun k=>midLower (earlyMid (labelPort_local s x T L hX hY hZ _))
 have hb:TapeLocal LowerActive (labelB s x T L):=fun k=>midLower (earlyMid (labelPort_local s x T L hX hY hZ _))
 have hc:TapeLocal LowerActive (labelC s x T L):=fun k=>midLower (earlyMid (labelPort_local s x T L hX hY hZ _))
 have hh:TapeLocal LowerActive (fun d=>(labelFold s x T L d).H):=fun k=>midLower (hH k)
 have he:TapeLocal LowerActive (fun d=>(labelFold s x T L d).err):=fun k=>midLower (herr k)
 have h215:LowerActive 215:=by unfold LowerActive;decide
 have h217:LowerActive 217:=by unfold LowerActive;decide
 have h228:LowerActive 228:=by unfold LowerActive;decide
 have h230:LowerActive 230:=by unfold LowerActive;decide
 have h241:LowerActive 241:=by unfold LowerActive;decide
 have h252:LowerActive 252:=by unfold LowerActive;decide
 exact ⟨lateDD_local s.raw s.q h215 h217 h241 hg p,lateYGeneral_local s.raw s.q h215 h217 h228 h230 h252 hg ha hb hc p,lateEGeneral_local s.raw s.q h215 h217 h228 h230 h241 h252 hg ha hb hc hh he p⟩
#print axioms labelLate_local_bank
end
end AtlasD6SourceLabel