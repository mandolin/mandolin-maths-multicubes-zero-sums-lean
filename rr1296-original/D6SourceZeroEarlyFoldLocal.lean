import D6SourceZeroEarlyVLocal
import D6SourceZeroEarlySupportG
import D6SourceGeneralLabelFoldLocal
import D6SourceGeneralLabelULocal
import D6SourceGeneralStartupErrLocal
import D6SourceFibreLocal
import D6SourceGeneralLabelFibreSpecs
set_option linter.all false
namespace AtlasD6ZeroEarly
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6PortLocality AtlasD6UniversalStart AtlasD6UniversalBank
open D6FormalActualPorts D6Tag1PhysicalOrchestration D6Tag1ActualUpperPorts D6ActualVmat GammaActualAllFixedNat
noncomputable section
abbrev ZeroMid (i:Fin 364):Prop := 143 ≤ i.val ∧ i.val < 215
lemma earlyZeroMid {f:(Fin 364→ℚ)→Port (Fin 364) ℚ}(h:Local ZeroEarly f):Local ZeroMid f:=local_widen h (fun i hi=>by have h0:=hi.1;have h1:=hi.2;exact ⟨h0, by omega⟩)
lemma zeroFibre_local (s:Start ℚ)(hX:∀j,DenSupport ZeroEarly (s.pts.x j))(hY:∀j,DenSupport ZeroEarly (s.pts.y j))(hZ:∀j,DenSupport ZeroEarly (s.pts.z j))(hE:∀j,DenSupport ZeroEarly (s.pts.E j))(j:Fin 4):
 TapeLocal ZeroMid (fun d=>(zeroFibre s d j).D) ∧ TapeLocal ZeroMid (fun d=>(zeroFibre s d j).u) ∧ TapeLocal ZeroMid (fun d=>(zeroFibre s d j).z) ∧ TapeLocal ZeroMid (fun d=>(zeroFibre s d j).v):=by
 refine ⟨fun k=>?_,fun k=>?_,fun k=>?_,fun k=>?_⟩
 · exact earlyZeroMid (fourD_local s.raw s.q s.pts hY hZ j (Fin.cast (by have:=width_pos_tag1 j;omega) k))
 · exact earlyZeroMid (zeroU_local s hX hY hZ j (Fin.cast (by have:=width_pos_tag1 j;omega) k))
 · exact earlyZeroMid (fourZ_local s.raw s.q s.pts hX hY hZ j (Fin.cast (by have:=width_pos_tag1 j;omega) k))
 · exact earlyZeroMid (fourV_local s.raw s.q s.pts hX hY hZ hE j (Fin.cast (by have:=width_pos_tag1 j;omega) k))
variable (s:Start ℚ)
variable (hX:∀j,DenSupport ZeroEarly (s.pts.x j))(hY:∀j,DenSupport ZeroEarly (s.pts.y j))(hZ:∀j,DenSupport ZeroEarly (s.pts.z j))(hE:∀j,DenSupport ZeroEarly (s.pts.E j))
include hX hY hZ hE
theorem zeroFold_local :
 TapeLocal ZeroMid (fun d=>(zeroFold s d).H) ∧ TapeLocal ZeroMid (fun d=>(zeroFold s d).G) ∧ TapeLocal ZeroMid (fun d=>(zeroFold s d).err):=by
 have hA:TapeLocal ZeroMid ((fun d=>zeroA (zeroAA s d))):=fun k=>earlyZeroMid (zeroAA_local s hX hY hZ _)
 have hB:TapeLocal ZeroMid ((fun d=>zeroB (zeroAA s d))):=fun k=>earlyZeroMid (zeroAA_local s hX hY hZ _)
 have hC:TapeLocal ZeroMid ((fun d=>zeroC (zeroAA s d))):=fun k=>earlyZeroMid (zeroAA_local s hX hY hZ _)
 have hH:TapeLocal ZeroMid (fun d=>(zeroStage0 s d).H):=fun k=>earlyZeroMid (zeroH0_local s k)
 have hG:TapeLocal ZeroMid (fun d=>(zeroStage0 s d).G):=fun k=>earlyZeroMid (zeroG0_local s hX hY hZ k)
 have hr:TapeLocal ZeroMid (fun d=>(zeroStage0 s d).err):=fun k=>earlyZeroMid (const_local ZeroEarly 0)
 obtain ⟨hd0,hu0,hz0,hv0⟩:=zeroFibre_local s hX hY hZ hE 0
 obtain ⟨hd1,hu1,hz1,hv1⟩:=zeroFibre_local s hX hY hZ hE 1
 obtain ⟨hd2,hu2,hz2,hv2⟩:=zeroFibre_local s hX hY hZ hE 2
 obtain ⟨hd3,hu3,hz3,hv3⟩:=zeroFibre_local s hX hY hZ hE 3
 have hs1:=physicalFibreGeneral_local s.raw 0 (by decide :ZeroMid (supportRead 0)) hH hG hr hA hB hC hd0 hu0 hz0 hv0
 have hs2:=physicalFibreGeneral_local s.raw 1 (by decide :ZeroMid (supportRead 1)) hs1.1 hs1.2.1 hs1.2.2 hA hB hC hd1 hu1 hz1 hv1
 have hs3:=physicalFibreGeneral_local s.raw 2 (by decide :ZeroMid (supportRead 2)) hs2.1 hs2.2.1 hs2.2.2 hA hB hC hd2 hu2 hz2 hv2
 exact physicalFibreGeneral_local s.raw 3 (by decide :ZeroMid (supportRead 3)) hs3.1 hs3.2.1 hs3.2.2 hA hB hC hd3 hu3 hz3 hv3
#print axioms zeroFold_local
end
end AtlasD6ZeroEarly
