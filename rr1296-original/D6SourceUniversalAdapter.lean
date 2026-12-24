import D6SourceUniversalStage
import D6SourceFinalPoly
import D6CleanExactStageAdapter
set_option linter.all false
namespace AtlasD6SourceUniversal
open AtlasD6SourceCell AtlasD6SourceExactAudit AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6ExactStartAdapter AtlasD6ExactStageAdapter AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasD6ActualStartupValues AtlasD6ActualFinalPoly
open D6Tag1PhysicalOrchestration
noncomputable section
lemma sourceEqS0 (d:Fin 364→PP):sourceS0 Pstart d=sourceStageP d:=by
 unfold sourceS0 sourceStageP
 rw [equ,eqii,eqaa,eqeu,eqei]
 rfl
lemma sourceEqh0 (d:Fin 364→PP):h0 Pstart d=sourceH0P d:=congrArg Stage.H (sourceEqS0 d)
lemma sourceEqg0 (d:Fin 364→PP):g0 Pstart d=sourceG0P d:=congrArg Stage.G (sourceEqS0 d)
lemma sourceEqh1 (d:Fin 364→PP):h1 Pstart d=sourceH1P d:=by
 unfold h1 sourceH1P
 rw [sourceEqh0,eqdX]
lemma sourceEqh2 (d:Fin 364→PP):h2 Pstart d=sourceH2P d:=by
 unfold h2 sourceH2P
 rw [sourceEqh1,eqdX]
lemma sourceEqh3 (d:Fin 364→PP):h3 Pstart d=sourceH3P d:=by
 unfold h3 sourceH3P
 rw [sourceEqh2,eqdX]
lemma sourceEqsup (j:Fin 4)(d:Fin 364→PP):sup Pstart j d=sourceSupP j d:=by
 unfold sup sourceSupP
 simp only [eqdX,sourceEqh0,sourceEqh1,sourceEqh2,sourceEqh3]
lemma sourceEqAllSupport (base:Fin 364→PP):allSupport Pstart base=sourceAllSupportP base:=by
 unfold allSupport sourceAllSupportP
 simp only [eqdbank,sourceEqsup]
 rfl
lemma sourceEqdpFull (base:Fin 364→PP):dpFull Pstart base=sourceDpFull base:=by
 unfold dpFull sourceDpFull
 rw [eqdbank,sourceEqAllSupport]

lemma sourceEqg1 (d:Fin 364→PP):g1 Pstart d=sourceG1P d:=by
 unfold g1 sourceG1P
 rw [eqdX,sourceEqg0]
lemma sourceEqg2 (d:Fin 364→PP):g2 Pstart d=sourceG2P d:=by
 unfold g2 sourceG2P
 rw [eqdX,sourceEqg1]
lemma sourceEqg3 (d:Fin 364→PP):g3 Pstart d=sourceG3P d:=by
 unfold g3 sourceG3P
 rw [eqdX,sourceEqg2]
lemma sourceEqg4 (d:Fin 364→PP):g4 Pstart d=sourceG4P d:=by
 unfold g4 sourceG4P
 rw [eqdX,sourceEqg3]

lemma sourceEqroot215 (base:Fin 364→PP):root215 Pstart base=sourceRoot215P base:=by
 unfold root215 sourceRoot215P
 simp only [sourceEqg4,sourceEqdpFull]
 rfl

lemma sourceEqproj (d:Fin 364→PP):proj Pstart d=sourceProjP d:=by
 unfold proj sourceProjP
 rw [sourceEqg4,eqa,eqb,eqc]
 rfl
lemma sourceEqroot228 (base:Fin 364→PP):root228 Pstart base=sourceRoot228P base:=by
 unfold root228 sourceRoot228P
 simp only [sourceEqproj,sourceEqdpFull]
 rfl
theorem sourceSameBank:AtlasD6SourceUniversal.bank Pstart=sourceBank:=by
 unfold AtlasD6SourceUniversal.bank sourceBank sourceFullBankP
 rw [sourceEqdpFull,sourceEqroot228,sourceEqroot215,eqlate]

lemma sourceEqS1 (d:Fin 364→PP):S1 Pstart d=sourceS1P d:=by
 unfold S1 sourceS1P
 rw [sourceEqS0,eqa,eqb,eqc,eqPacked]
 rfl
lemma sourceEqS2 (d:Fin 364→PP):S2 Pstart d=sourceS2P d:=by
 unfold S2 sourceS2P
 rw [sourceEqS1,eqa,eqb,eqc,eqPacked]
 rfl
lemma sourceEqS3 (d:Fin 364→PP):S3 Pstart d=sourceS3P d:=by
 unfold S3 sourceS3P
 rw [sourceEqS2,eqa,eqb,eqc,eqPacked]
 rfl
lemma sourceEqS4 (d:Fin 364→PP):S4 Pstart d=sourceS4P d:=by
 unfold S4 sourceS4P
 rw [sourceEqS3,eqa,eqb,eqc,eqPacked]
 rfl
theorem sourceSameStage:stage Pstart=sourceStP:=by
 unfold stage sourceStP
 have H:(S4 Pstart (bank Pstart):Stage PP 25 10 34)=(sourceS4P (bank Pstart):Stage PP 25 10 34):=sourceEqS4 _
 rw [sourceSameBank] at H
 rw [sourceSameBank]
 exact H
lemma sourceSameD:lateD Pstart=sourceLateDP:=by
 unfold lateD sourceLateDP
 rw [sourceSameBank,sourceSameStage]
 rfl
lemma sourceSameY:lateYY Pstart=sourceLateYP:=by
 unfold lateYY sourceLateYP
 rw [sourceSameBank,sourceSameStage,eqa,eqb,eqc]
 rfl
lemma sourceSameE:lateEE Pstart=sourceLateEP:=by
 unfold lateEE sourceLateEP
 rw [sourceSameBank,sourceSameStage,eqa,eqb,eqc]
 rfl
theorem sourceSameOut:out Pstart=sourceOutP:=by
 unfold out sourceOutP sourceUpperP
 rw [sourceSameBank,sourceSameD,sourceSameY,sourceSameE]
 rfl

#print axioms sourceSameOut
end
end AtlasD6SourceUniversal
