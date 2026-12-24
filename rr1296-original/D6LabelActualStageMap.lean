import D6LabelActualMap
set_option linter.all false
namespace AtlasD6LabelActualMap
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration
open AtlasD6LabelActualStage AtlasD6LabelRootBank AtlasD6LabelRootSupport AtlasD6LabelHNMaps AtlasD6UniversalStart AtlasD6GenericActualStart AtlasD6GenericLabelPacks AtlasD6GenericLabelFold AtlasD6LabelStageMap AtlasD6StageMap AtlasD6PortMap AtlasD6PortOpsMap AtlasD6KxMap AtlasD6GenericLabelHN GammaActualAllFixedNat
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
noncomputable section
variable (x:Tag)(C:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(s:Start A)
lemma lS0_map (f:A→+*B)(d:Fin 364→A):
 stageMap f (lS0 x C s d)=lS0 x C (mapStart f s) (f∘d):=by
 unfold stageMap lS0 label_stage0
 simp only [labelLift_Gmap,labelLift_Emap,labelH_map,labelN_map,lu_map,li_map,const_map,eu_mapL,ei_mapL,lAA_map]
 congr 1
 funext j
 simp only [Function.comp_apply,kxval_map,lu_map,li_map,const_map,eu_mapL,ei_mapL]
 have hh:=congrFun (labelH_map x f d (lu s d) (li s d) (pConst s.q) (leu s d) (lei s d)) j.val
 simp only [Function.comp_apply,lu_map,li_map,const_map,eu_mapL,ei_mapL] at hh
 rw [hh];rfl
lemma lS1_map (f:A→+*B)(d:Fin 364→A):
 stageMap f (lS1 x C s d)=lS1 x C (mapStart f s) (f∘d):=by
 unfold lS1
 rw [labelStep_map,lS0_map,lA_map,lB_map,lC_map,lF_map]
 rfl
lemma lS2_map (f:A→+*B)(d:Fin 364→A):
 stageMap f (lS2 x C s d)=lS2 x C (mapStart f s) (f∘d):=by
 unfold lS2
 rw [labelStep_map,lS1_map,lA_map,lB_map,lC_map,lF_map]
 rfl
lemma lS3_map (f:A→+*B)(d:Fin 364→A):
 stageMap f (lS3 x C s d)=lS3 x C (mapStart f s) (f∘d):=by
 unfold lS3
 rw [labelStep_map,lS2_map,lA_map,lB_map,lC_map,lF_map]
 rfl
lemma lS4_map (f:A→+*B)(d:Fin 364→A):
 stageMap f (lS4 x C s d)=lS4 x C (mapStart f s) (f∘d):=by
 unfold lS4
 rw [labelStep_map,lS3_map,lA_map,lB_map,lC_map,lF_map]
 rfl
theorem actual_label_stage_map (f:A→+*B):
 stageMap f (lS4 x C s (lbank x C s))=lS4 x C (mapStart f s) (lbank x C (mapStart f s)):=by
 rw [lS4_map,lbank_map]
#print axioms actual_label_stage_map
end
end AtlasD6LabelActualMap