import D6SourceMultiGeneralEarlyRawLocality
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6UniversalStart D6FormalActualPorts D6Tag1PhysicalOrchestration D6Tag1ActualUpperPorts GammaActualAllFixedNat
local notation "PT" => Port (Fin 364) ℤ
lemma genericFibre_agree215 (d raw w:Fin 364→ℤ)(j:Fin 4){n h l m la lb lc:Nat}(st:Stage ℤ h l m)
 (a:Fin la→PT)(b:Fin lb→PT)(c:Fin lc→PT)(f:RawFibre ℤ n)(hp:∀k,k.val<215→w k=raw k):
 physicalFibreGeneral d w j st a b c f=physicalFibreGeneral d raw j st a b c f:=by
 have H1:=hp (supportRead j) (by unfold supportRead;simp;omega)
 have H2:=hp (supportReadNext j) (by unfold supportReadNext;simp;omega)
 unfold physicalFibreGeneral materializeGeneral supportInv supportE actualSupportInv
 rw [H1,H2]
variable (s:Start ℤ)(w d:Fin 364→ℤ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(h:∀k,k.val<215→w k=s.raw k)
include h
lemma generalS1_agree215:labelS1 {s with raw:=w} x T L d=labelS1 s x T L d:=by
 have h0:∀k:Fin 364,k.val<207→w k=s.raw k:=fun k hk=>h k (by omega)
 obtain ⟨ha,hb,hc⟩:=labelPacks_agree207 s w d x T L h0
 unfold labelS1
 rw [labelStage_agree207 s w d x T L h0,ha,hb,hc,labelFibre_agree207 s w d x T L h0]
 exact genericFibre_agree215 d s.raw w 0 _ _ _ _ _ h
lemma generalS2_agree215:labelS2 {s with raw:=w} x T L d=labelS2 s x T L d:=by
 have h0:∀k:Fin 364,k.val<207→w k=s.raw k:=fun k hk=>h k (by omega)
 obtain ⟨ha,hb,hc⟩:=labelPacks_agree207 s w d x T L h0
 unfold labelS2
 rw [generalS1_agree215 s w d x T L h,ha,hb,hc,labelFibre_agree207 s w d x T L h0]
 exact genericFibre_agree215 d s.raw w 1 _ _ _ _ _ h
lemma generalS3_agree215:labelS3 {s with raw:=w} x T L d=labelS3 s x T L d:=by
 have h0:∀k:Fin 364,k.val<207→w k=s.raw k:=fun k hk=>h k (by omega)
 obtain ⟨ha,hb,hc⟩:=labelPacks_agree207 s w d x T L h0
 unfold labelS3
 rw [generalS2_agree215 s w d x T L h,ha,hb,hc,labelFibre_agree207 s w d x T L h0]
 exact genericFibre_agree215 d s.raw w 2 _ _ _ _ _ h
lemma generalFold_agree215:labelFold {s with raw:=w} x T L d=labelFold s x T L d:=by
 have h0:∀k:Fin 364,k.val<207→w k=s.raw k:=fun k hk=>h k (by omega)
 obtain ⟨ha,hb,hc⟩:=labelPacks_agree207 s w d x T L h0
 unfold labelFold
 rw [generalS3_agree215 s w d x T L h,ha,hb,hc,labelFibre_agree207 s w d x T L h0]
 exact genericFibre_agree215 d s.raw w 3 _ _ _ _ _ h
lemma generalFoldG_agree215:labelFoldG {s with raw:=w} x T L d=labelFoldG s x T L d:=by
 unfold labelFoldG
 rw [generalFold_agree215 s w d x T L h]
#print axioms generalFold_agree215
end AtlasD6SourceMultiCRT
