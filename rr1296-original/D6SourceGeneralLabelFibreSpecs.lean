import D6SourceGeneralLabelInitialResidual
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortLocality AtlasD6FourDLocality
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6LiteralTapes D6ActualVmat D6LiteralAdjMV D6ActualProjectedTagOne D6Tag1ActualProjective D6PhysicalMovingInputs
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined GammaActualActiveFloor
noncomputable section
variable {K:Type*}[Field K][CharZero K]
variable (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
lemma labelFibre_D (d:Fin 364→ℚ)(j:Fin 4):(labelFibre s x T L d j).D=(fourStage d s.raw s.q s.pts j).D:=rfl
lemma labelFibre_z (d:Fin 364→ℚ)(j:Fin 4):(labelFibre s x T L d j).z=(fourStage d s.raw s.q s.pts j).z:=rfl
lemma labelFibre_v (d:Fin 364→ℚ)(j:Fin 4):(labelFibre s x T L d j).v=(fourStage d s.raw s.q s.pts j).v:=rfl
attribute [local irreducible] labelU
lemma labelFibre_u (d:Fin 364→ℚ)(j:Fin 4):(labelFibre s x T L d j).u=(fun k=>labelU s x T L d j (Fin.cast (by have:=width_pos_tag1 j;omega) k)):=by unfold labelFibre; rfl
attribute [local irreducible] labelFibre fourStage
lemma labelFibre_readD (φ:ℚ→+*K)(d:Fin 364→ℚ)(j:Fin 4):
 pol φ d (labelFibre s x T L d j).D=pol φ d (fourStageD d s.raw s.q s.pts j):=by
 rw [labelFibre_D]
 unfold fourStageD
 exact (pol_fin_cast_read φ d (by have:=width_pos_tag1 j;omega:width j+1=width j-1+2) _).symm
lemma labelFibre_readz (φ:ℚ→+*K)(d:Fin 364→ℚ)(j:Fin 4):
 pol φ d (labelFibre s x T L d j).z=pol φ d (fourStageZ d s.raw s.q s.pts j):=by
 rw [labelFibre_z]
 unfold fourStageZ
 exact (pol_fin_cast_read φ d (by have:=width_pos_tag1 j;omega:width j=width j-1+1) _).symm
lemma labelFibre_readv (φ:ℚ→+*K)(d:Fin 364→ℚ)(j:Fin 4):
 pol φ d (labelFibre s x T L d j).v=pol φ d (fourStageV d s.raw s.q s.pts j):=by
 rw [labelFibre_v]
 unfold fourStageV
 exact (pol_fin_cast_read φ d (by have:=width_pos_tag1 j;omega:width j=width j-1+1) _).symm
lemma labelFibre_readu (φ:ℚ→+*K)(d:Fin 364→ℚ)(j:Fin 4):
 pol φ d (labelFibre s x T L d j).u=pol φ d (labelU s x T L d j):=by
 rw [labelFibre_u]
 exact pol_fin_cast_read φ d (by have:=width_pos_tag1 j;omega:width j-1+1=width j) _
lemma labelFibre_reads (φ:ℚ→+*K)(d:Fin 364→ℚ)(j:Fin 4):
 let f:=labelFibre s x T L d j
 pol φ d f.D=pol φ d (fourStageD d s.raw s.q s.pts j) ∧
 pol φ d f.z=pol φ d (fourStageZ d s.raw s.q s.pts j) ∧
 pol φ d f.v=pol φ d (fourStageV d s.raw s.q s.pts j) ∧
 pol φ d f.u=pol φ d (labelU s x T L d j):=⟨labelFibre_readD s x T L φ d j,labelFibre_readz s x T L φ d j,labelFibre_readv s x T L φ d j,labelFibre_readu s x T L φ d j⟩
attribute [local irreducible] fourStageD fourStageZ fourStageV
theorem labelFibre_specs (φ:ℚ→+*K)(d:Fin 364→ℚ)(hd:∀j,φ (d j)≠0)
 (h:FourLowerSession φ d s.raw s.q s.pts)(h181:d 181=s.raw 181+s.raw 182*s.q)(j:Fin 4):
 let f:=labelFibre s x T L d j
 let a:=labelA s x T L d
 let b:=labelB s x T L d
 let c:=labelC s x T L d
 (pol φ d f.D).Monic ∧ (pol φ d f.D).natDegree=width j-1+1 ∧
 ((pol φ d f.z)^3-GammaActualLowerTerminal.P)%ₘ(pol φ d f.D)=C (φ s.q)*pol φ d f.v ∧
 (pol φ d a+pol φ d b*pol φ d f.z+pol φ d c*(pol φ d f.z)^2)%ₘ(pol φ d f.D)=C (φ s.q)*pol φ d f.u:=by
 have hn:=fourStage_regular_norm φ d s.raw hd s.q s.pts h j
 have hm:∀j,(pol φ d (fourStageD d s.raw s.q s.pts j)).Monic:=fun j=>(fourStage_regular_norm φ d s.raw hd s.q s.pts h j).1
 have hdeg:∀j,(pol φ d (fourStageD d s.raw s.q s.pts j)).natDegree=width j:=fun j=>(fourStage_regular_norm φ d s.raw hd s.q s.pts h j).2.1
 have hp:=generalProjected_centered_U φ d s.raw hd s.q L (labelRank x) T (fourStageD d s.raw s.q s.pts) (fourStageZ d s.raw s.q s.pts) hm hdeg (.localized (u s d)) (.localized (ii s d)) h181 j
 obtain ⟨dEq,zEq,vEq,uEq⟩:=labelFibre_reads s x T L φ d j
 have hwidth:width j-1+1=width j:=by have:=width_pos_tag1 j;omega
 dsimp only
 refine ⟨?_,?_,?_,?_⟩
 · rw [dEq];exact hn.1
 · rw [dEq,hwidth];exact hn.2.1
 · rw [dEq,zEq,vEq];exact hn.2.2
 · rw [dEq,zEq,uEq]
   unfold labelU labelA labelB labelC labelAA labelV
   exact hp
#print axioms labelFibre_reads
#print axioms labelFibre_specs
end
end AtlasD6SourceLabel