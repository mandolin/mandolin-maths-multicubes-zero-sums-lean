import D6SourceGeneralLabelFibreSpecs
import D6SourceZeroTagCenteredU
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortLocality AtlasD6FourDLocality
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6LiteralTapes D6ActualVmat D6LiteralAdjMV D6ActualProjectedTagOne D6Tag1ActualProjective D6PhysicalMovingInputs
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined GammaActualActiveFloor
noncomputable section
variable {K:Type*}[Field K][CharZero K]
variable (s:Start ℚ)
lemma zeroFibre_D (d:Fin 364→ℚ)(j:Fin 4):(zeroFibre s d j).D=(fourStage d s.raw s.q s.pts j).D:=rfl
lemma zeroFibre_z (d:Fin 364→ℚ)(j:Fin 4):(zeroFibre s d j).z=(fourStage d s.raw s.q s.pts j).z:=rfl
lemma zeroFibre_v (d:Fin 364→ℚ)(j:Fin 4):(zeroFibre s d j).v=(fourStage d s.raw s.q s.pts j).v:=rfl
attribute [local irreducible] zeroU
lemma zeroFibre_u (d:Fin 364→ℚ)(j:Fin 4):(zeroFibre s d j).u=(fun k=>zeroU s d j (Fin.cast (by have:=width_pos_tag1 j;omega) k)):=by unfold zeroFibre; rfl
attribute [local irreducible] zeroFibre fourStage
lemma zeroFibre_readD (φ:ℚ→+*K)(d:Fin 364→ℚ)(j:Fin 4):
 pol φ d (zeroFibre s d j).D=pol φ d (fourStageD d s.raw s.q s.pts j):=by
 rw [zeroFibre_D]
 unfold fourStageD
 exact (pol_fin_cast_read φ d (by have:=width_pos_tag1 j;omega:width j+1=width j-1+2) _).symm
lemma zeroFibre_readz (φ:ℚ→+*K)(d:Fin 364→ℚ)(j:Fin 4):
 pol φ d (zeroFibre s d j).z=pol φ d (fourStageZ d s.raw s.q s.pts j):=by
 rw [zeroFibre_z]
 unfold fourStageZ
 exact (pol_fin_cast_read φ d (by have:=width_pos_tag1 j;omega:width j=width j-1+1) _).symm
lemma zeroFibre_readv (φ:ℚ→+*K)(d:Fin 364→ℚ)(j:Fin 4):
 pol φ d (zeroFibre s d j).v=pol φ d (fourStageV d s.raw s.q s.pts j):=by
 rw [zeroFibre_v]
 unfold fourStageV
 exact (pol_fin_cast_read φ d (by have:=width_pos_tag1 j;omega:width j=width j-1+1) _).symm
lemma zeroFibre_readu (φ:ℚ→+*K)(d:Fin 364→ℚ)(j:Fin 4):
 pol φ d (zeroFibre s d j).u=pol φ d (zeroU s d j):=by
 rw [zeroFibre_u]
 exact pol_fin_cast_read φ d (by have:=width_pos_tag1 j;omega:width j-1+1=width j) _
lemma zeroFibre_reads (φ:ℚ→+*K)(d:Fin 364→ℚ)(j:Fin 4):
 let f:=zeroFibre s d j
 pol φ d f.D=pol φ d (fourStageD d s.raw s.q s.pts j) ∧
 pol φ d f.z=pol φ d (fourStageZ d s.raw s.q s.pts j) ∧
 pol φ d f.v=pol φ d (fourStageV d s.raw s.q s.pts j) ∧
 pol φ d f.u=pol φ d (zeroU s d j):=⟨zeroFibre_readD s φ d j,zeroFibre_readz s φ d j,zeroFibre_readv s φ d j,zeroFibre_readu s φ d j⟩
attribute [local irreducible] fourStageD fourStageZ fourStageV
theorem zeroFibre_specs (φ:ℚ→+*K)(d:Fin 364→ℚ)(hd:∀j,φ (d j)≠0)
 (h:FourLowerSession φ d s.raw s.q s.pts)(h181:d 181=s.raw 181+s.raw 182*s.q)(j:Fin 4):
 let f:=zeroFibre s d j
 let a:=zeroA (zeroAA s d)
 let b:=zeroB (zeroAA s d)
 let c:=zeroC (zeroAA s d)
 (pol φ d f.D).Monic ∧ (pol φ d f.D).natDegree=width j-1+1 ∧
 ((pol φ d f.z)^3-GammaActualLowerTerminal.P)%ₘ(pol φ d f.D)=C (φ s.q)*pol φ d f.v ∧
 (pol φ d a+pol φ d b*pol φ d f.z+pol φ d c*(pol φ d f.z)^2)%ₘ(pol φ d f.D)=C (φ s.q)*pol φ d f.u:=by
 have hn:=fourStage_regular_norm φ d s.raw hd s.q s.pts h j
 have hm:∀j,(pol φ d (fourStageD d s.raw s.q s.pts j)).Monic:=fun j=>(fourStage_regular_norm φ d s.raw hd s.q s.pts h j).1
 have hdeg:∀j,(pol φ d (fourStageD d s.raw s.q s.pts j)).natDegree=width j:=fun j=>(fourStage_regular_norm φ d s.raw hd s.q s.pts h j).2.1
 have hp:=zero_direct_centered_U φ d hd s hm hdeg h181 j
 obtain ⟨dEq,zEq,vEq,uEq⟩:=zeroFibre_reads s φ d j
 have hwidth:width j-1+1=width j:=by have:=width_pos_tag1 j;omega
 dsimp only
 refine ⟨?_,?_,?_,?_⟩
 · rw [dEq];exact hn.1
 · rw [dEq,hwidth];exact hn.2.1
 · rw [dEq,zEq,vEq];exact hn.2.2
 · rw [dEq,zEq,uEq]
   exact hp
#print axioms zeroFibre_reads
#print axioms zeroFibre_specs
end
end AtlasD6SourceLabel
