import D6SourceGeneralLateMap
import D6SourceGeneralStageMap
import D6SourceUniversalStart
import D6CleanUniversalStage
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6SourceUniversal AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6FourZMap AtlasD6FourVMap AtlasD6StageMap AtlasD6UniversalStage D6FormalActualPorts D6Tag1ActualUpperPorts D6ActualVmat D6Tag1PhysicalOrchestration GammaActualAllFixedNat Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
variable (s:Start A)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
local notation "PA" => Port (Fin 364) A
noncomputable section
def labelV (d:Fin 364→A):Matrix (Fin 18) (Fin 24) PA:=
 actualProjectedGeneral d (labelRank x) T (fourStageD d s.raw s.q s.pts) (fourStageZ d s.raw s.q s.pts) (.localized (u s d)) (.localized (ii s d))
def labelAA (d:Fin 364→A):Fin 24→PA:=aaGeneral d s.raw s.q L (labelV s x T d)
def labelU (d:Fin 364→A)(j:Fin 4)(k:Fin (width j)):PA:=uLaneGeneral d s.raw s.q L (labelV s x T d) (row j k)
def labelA (d:Fin 364→A):Fin (labelRank x+4)→PA:=generalPortA (labelRank x) T d (.localized (u s d)) (.localized (ii s d)) (.plain s.q) (labelAA s x T L d)
def labelB (d:Fin 364→A):Fin (labelRank x+2)→PA:=generalPortB (labelRank x) T d (.localized (u s d)) (.localized (ii s d)) (.plain s.q) (labelAA s x T L d)
def labelC (d:Fin 364→A):Fin (labelRank x)→PA:=generalPortC (labelRank x) T d (.localized (u s d)) (.localized (ii s d)) (.plain s.q) (labelAA s x T L d)
def labelStage0 (d:Fin 364→A):Stage A (x.dH+1) 28 (3*labelRank x+10):=
 sourceGeneralStage x.dH (labelRank x) (tagExp x) T d (.localized (u s d)) (.localized (ii s d)) (.plain s.q) (.localized (eu s d)) (.localized (ei s d)) (labelAA s x T L d)
def labelFibre (d:Fin 364→A)(j:Fin 4):RawFibre A (width j-1):=
 let src:=fourStage d s.raw s.q s.pts j
 ⟨src.D,(fun k=>labelU s x T L d j (Fin.cast (by have:=width_pos_tag1 j;omega) k)),src.z,src.v⟩
lemma labelV_map (f:A→+*B)(d:Fin 364→A):
 (labelV s x T d).map (portMap f)=labelV (mapStart f s) x T (f∘d):=by
 unfold labelV
 rw [actualProjectedGeneral_map]
 simp only [cellMap,map_u,map_ii]
 congr 1
 · funext j k
   exact fourD_map f d s.raw s.q s.pts j k
 · funext j k
   exact fourZ_map f d s.raw s.q s.pts j k
lemma labelAA_map (f:A→+*B)(d:Fin 364→A):portMap f∘labelAA s x T L d=labelAA (mapStart f s) x T L (f∘d):=by
 unfold labelAA
 rw [aaGeneral_map,labelV_map]
 rfl
lemma labelU_map (f:A→+*B)(d:Fin 364→A)(j:Fin 4)(k:Fin (width j)):
 portMap f (labelU s x T L d j k)=labelU (mapStart f s) x T L (f∘d) j k:=by
 unfold labelU
 rw [uLaneGeneral_map,labelV_map]
 rfl
lemma labelA_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘labelA s x T L d=labelA (mapStart f s) x T L (f∘d):=by
 obtain ⟨S,hS⟩:=hf
 funext j
 unfold labelA generalPortA
 rw [Function.comp_apply,generalPort_map f S hS,labelAA_map]
 simp only [cellMap,map_u,map_ii,mapStart]
lemma labelB_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘labelB s x T L d=labelB (mapStart f s) x T L (f∘d):=by
 obtain ⟨S,hS⟩:=hf
 funext j
 unfold labelB generalPortB
 rw [Function.comp_apply,generalPort_map f S hS,labelAA_map]
 simp only [cellMap,map_u,map_ii,mapStart]
lemma labelC_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘labelC s x T L d=labelC (mapStart f s) x T L (f∘d):=by
 obtain ⟨S,hS⟩:=hf
 funext j
 unfold labelC generalPortC
 rw [Function.comp_apply,generalPort_map f S hS,labelAA_map]
 simp only [cellMap,map_u,map_ii,mapStart]
lemma labelStage0_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):
 stageMap f (labelStage0 s x T L d)=labelStage0 (mapStart f s) x T L (f∘d):=by
 obtain ⟨S,hS⟩:=hf
 unfold labelStage0
 rw [sourceGeneralStage_map f S hS _ _ _ _ d (.localized (u s d)) (.localized (ii s d)) (.plain s.q) (.localized (eu s d)) (.localized (ei s d)) (by trivial) (by trivial) (by trivial) (by trivial),labelAA_map]
 simp only [cellMap,map_u,map_ii,map_eu,map_ei,mapStart]
lemma labelFibre_map (f:A→+*B)(d:Fin 364→A)(j:Fin 4):
 rawFibreMap f (labelFibre s x T L d j)=labelFibre (mapStart f s) x T L (f∘d) j:=by
 apply fibre_ext
 · funext k
   exact fourD_map f d s.raw s.q s.pts j (Fin.cast (by have := width_pos_tag1 j; omega) k)
 · funext k
   exact labelU_map s x T L f d j _
 · funext k
   exact fourZ_map f d s.raw s.q s.pts j (Fin.cast (by have := width_pos_tag1 j; omega) k)
 · funext k
   exact fourV_map f d s.raw s.q s.pts j (Fin.cast (by have := width_pos_tag1 j; omega) k)
#print axioms labelStage0_map
#print axioms labelFibre_map
end
end AtlasD6SourceLabel
