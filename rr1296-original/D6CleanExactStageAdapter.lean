import D6CleanExactStartAdapter
namespace AtlasD6ExactStageAdapter
open AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6ExactStartAdapter AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualFinalPoly AtlasD6ActualLatePoly
open D6Tag1PhysicalOrchestration
noncomputable section
lemma eqE0 (d:Fin 364→PP):E0 Pstart d=AtlasD6ActualStagePoly.E0P d:=by
 unfold E0 AtlasD6ActualStagePoly.E0P
 rw [equ,eqii,eqaa,eqeu,eqei]
 rfl
lemma eqS0 (d:Fin 364→PP):S0 Pstart d=AtlasD6ActualStagePoly.S0P d:=by
 unfold S0 AtlasD6ActualStagePoly.S0P
 rw [eqh0,eqg0,eqE0]
lemma eqPacked (d:Fin 364→PP)(j:Fin 4):packed Pstart d j=AtlasD6ActualStagePoly.packedP d j:=by
 unfold packed AtlasD6ActualStagePoly.packedP
 rw [equ,eqii]
 rfl
lemma eqS1 (d:Fin 364→PP):S1 Pstart d=AtlasD6ActualStagePoly.S1P d:=by
 unfold S1 AtlasD6ActualStagePoly.S1P
 rw [eqS0,eqa,eqb,eqc,eqPacked]
 rfl
lemma eqS2 (d:Fin 364→PP):S2 Pstart d=AtlasD6ActualStagePoly.S2P d:=by
 unfold S2 AtlasD6ActualStagePoly.S2P
 rw [eqS1,eqa,eqb,eqc,eqPacked]
 rfl
lemma eqS3 (d:Fin 364→PP):S3 Pstart d=AtlasD6ActualStagePoly.S3P d:=by
 unfold S3 AtlasD6ActualStagePoly.S3P
 rw [eqS2,eqa,eqb,eqc,eqPacked]
 rfl
lemma eqS4 (d:Fin 364→PP):S4 Pstart d=AtlasD6ActualStagePoly.S4P d:=by
 unfold S4 AtlasD6ActualStagePoly.S4P
 rw [eqS3,eqa,eqb,eqc,eqPacked]
 rfl
theorem sameStage:stage Pstart=stP:=by
 unfold stage stP
 have H:(S4 Pstart (bank Pstart):Stage PP 25 10 34)=(AtlasD6ActualStagePoly.S4P (bank Pstart):Stage PP 25 10 34):=eqS4 _
 rw [sameBank] at H
 rw [sameBank]
 exact H
lemma sameD:lateD Pstart=lateDP:=by
 unfold lateD lateDP
 rw [sameBank,sameStage]
 rfl
lemma sameY:lateYY Pstart=lateYP:=by
 unfold lateYY lateYP
 rw [sameBank,sameStage,eqa,eqb,eqc]
 rfl
lemma sameE:lateEE Pstart=lateEP:=by
 unfold lateEE lateEP
 rw [sameBank,sameStage,eqa,eqb,eqc]
 rfl
theorem sameOut:out Pstart=outP:=by
 unfold out outP upperP
 rw [sameBank,sameD,sameY,sameE]
 rfl
#print axioms sameOut
end
end AtlasD6ExactStageAdapter
