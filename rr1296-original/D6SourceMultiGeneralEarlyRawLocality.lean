import D6SourceGeneralLabelOutput
import RR1296D4B2ActualG4RawLocality
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank D6FormalActualPorts D6Tag1CenteredPhysical D6Tag1ActualUpperPorts
open RR1296D4B2ActualG4RawLocality RR1296D4B2ActualStartupRawLocality RR1296D4B2ActualEarlyRawLocality RR1296D4B2ActualFourCoeffsRawLocality
open Matrix GammaActualAllFixedNat
local notation "PT" => Port (Fin 364) ℤ
lemma generalCenter_agree207 (d raw w:Fin 364→ℤ)(q:ℤ)(L:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) PT)
 (h:∀k,k.val<207→w k=raw k):
 kCenterGeneral d w q L V=kCenterGeneral d raw q L V:=by
 funext j
 unfold kCenterGeneral
 rw [kernelRaw_agree207 d raw w _ _ h,h 181 (by decide),h 182 (by decide),h (reading183 (L j)) (by unfold reading183;simp;omega)]
lemma labelV_agree207 (s:Start ℤ)(w d:Fin 364→ℤ)(x:Tag)(T:LabelBasis (labelRank x))(h:∀k,k.val<207→w k=s.raw k):
 labelV {s with raw:=w} x T d=labelV s x T d:=by
 obtain ⟨hu,hi,_⟩:=all_early_inputs_agree207 s w d h
 obtain ⟨hD,hZ,_⟩:=fourStageDZV_agree175 d s.raw w s.q s.pts (fun k hk=>h k (by omega))
 unfold labelV
 rw [hu,hi]
 dsimp only
 rw [hD,hZ]
lemma labelAA_agree207 (s:Start ℤ)(w d:Fin 364→ℤ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(h:∀k,k.val<207→w k=s.raw k):
 labelAA {s with raw:=w} x T L d=labelAA s x T L d:=by
 unfold labelAA
 rw [labelV_agree207 s w d x T h]
 unfold aaGeneral
 dsimp only
 rw [generalCenter_agree207 d s.raw w s.q L _ h]
lemma labelU_agree207 (s:Start ℤ)(w d:Fin 364→ℤ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(h:∀k,k.val<207→w k=s.raw k):
 labelU {s with raw:=w} x T L d=labelU s x T L d:=by
 funext j k
 unfold labelU
 rw [labelV_agree207 s w d x T h]
 unfold uLaneGeneral
 dsimp only
 rw [generalCenter_agree207 d s.raw w s.q L _ h]
lemma labelPacks_agree207 (s:Start ℤ)(w d:Fin 364→ℤ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(h:∀k,k.val<207→w k=s.raw k):
 labelA {s with raw:=w} x T L d=labelA s x T L d ∧ labelB {s with raw:=w} x T L d=labelB s x T L d ∧ labelC {s with raw:=w} x T L d=labelC s x T L d:=by
 obtain ⟨hu,hi,_⟩:=all_early_inputs_agree207 s w d h
 simp only [labelA,labelB,labelC,hu,hi,labelAA_agree207 s w d x T L h,and_self]
lemma labelStage_agree207 (s:Start ℤ)(w d:Fin 364→ℤ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(h:∀k,k.val<207→w k=s.raw k):
 labelStage0 {s with raw:=w} x T L d=labelStage0 s x T L d:=by
 obtain ⟨hu,hi,_⟩:=all_early_inputs_agree207 s w d h
 obtain ⟨heu,hei⟩:=fixed_errors_raw_agree207 s w d h
 unfold labelStage0
 rw [hu,hi,heu,hei,labelAA_agree207 s w d x T L h]
lemma labelFibre_agree207 (s:Start ℤ)(w d:Fin 364→ℤ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(h:∀k,k.val<207→w k=s.raw k):
 labelFibre {s with raw:=w} x T L d=labelFibre s x T L d:=by
 funext j
 unfold labelFibre
 rw [labelU_agree207 s w d x T L h]
 dsimp only
 rw [fourStage_agree175 d s.raw w s.q s.pts j (fun k hk=>h k (by omega))]
#print axioms labelStage_agree207
#print axioms labelFibre_agree207
end AtlasD6SourceMultiCRT
