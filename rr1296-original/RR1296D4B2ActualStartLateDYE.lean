import RR1296D4B2ActualStartProjNeutral
import RR1296D4B2ActualStageRawLocality
import RR1296D4B2ActualLateDYEExact
namespace RR1296D4B2ActualStartLateDYE
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalComp36 D6Tag1ActualCRT D6LiteralAdjMV D6Tag1PhysicalOrchestration AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage RR1296D4B2ActualLateDYEExact RR1296D4B2ActualStageRawLocality RR1296D4B2ActualG4RawLocality
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_stage_late_DYE (s:Start ℤ)(q:ℕ)(hq:q≠0)(hqs:s.q=q)
 (D Y E:ℚ[X])(D0 Y0:ℤ[X])(hm:D0.Monic)(hn:D0.natDegree=9)(hy:Y0.natDegree<9)
 (hD0:D0.map φ=D)(hY0:Y0.map φ=Y)
 (hD:∀k:Fin 9,((rescaleD one (phasePort false) (h215Tape one s.raw (g4 s one)) (D0Tape one s.raw s.q (g4 s one)) k).num:ZMod q)=(D0.coeff k.val:ZMod q))
 (hY:∀k:Fin 9,((rescaleZ one (phasePort false) (h215Tape one s.raw (g4 s one)) (lateZ one s.raw s.q (g4 s one) (aPack s one) (bPack s one) (cPack s one)) k).num:ZMod q)=(Y0.coeff k.val:ZMod q))
 (h215:s.raw 215*(lead215 (g4 s one)).num+s.raw 216*s.q=1)
 (h217:s.raw 217+s.raw 218*s.q=1)(h228:s.raw 228*(proj s one).num+s.raw 229*s.q=1)(h230:s.raw 230+s.raw 231*s.q=1)
 (hN:residual φ one s.q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ one (aPack s one)) (pol φ one (bPack s one)) (pol φ one (cPack s one))) (S4 s one))
 (hE:(Y^3-GammaActualUpperPE.Pe (1:ℚ))%ₘD=C (q:ℚ)*E):
 ∃w:Fin 364→ℤ,(∀k,k.val<241→w k=s.raw k)∧w 241+w 242*s.q=1∧w 252+w 253*s.q=1∧
 (let t:Start ℤ:={s with raw:=w}
 bankPoly φ one (lateDD one w t.q (g4 t one) false)=D ∧
 bankPoly φ one (lateY one w t.q (g4 t one) false (aPack t one) (bPack t one) (cPack t one))=Y ∧
 bankPoly φ one (lateE one w t.q (g4 t one) false (aPack t one) (bPack t one) (cPack t one) (S4 t one).H (S4 t one).err)=E):=by
 have N:=hN
 unfold D6Tag1PhysicalOrchestration.residual at N
 rw [stageG_eq_g4] at N
 unfold proj at h228
 rw [hqs] at hD hY h215 h217 h228 h230 N
 obtain ⟨w,hp,h241,h252,hWD,hWY,hWE⟩:=actual_late_DYE_reverse s.raw q hq (g4 s one) (aPack s one) (bPack s one) (cPack s one) D Y E D0 Y0 hm hn hy hD0 hY0 hD hY h215.symm h217.symm h228.symm h230.symm (S4 s one).H (S4 s one).err N hE
 refine ⟨w,hp,?_,?_,?_⟩
 · rwa [hqs]
 · rwa [hqs]
 dsimp only
 have G:=g4_agree207 s w one (fun k hk=>hp k (by omega))
 obtain ⟨A,B,C0⟩:=packs_agree207 s w one (fun k hk=>hp k (by omega))
 have S:=S4_agree215 s w one (fun k hk=>hp k (by omega))
 rw [G,A,B,C0,S]
 exact ⟨by simpa only [hqs] using hWD,by simpa only [hqs] using hWY,by simpa only [hqs] using hWE⟩
#print axioms actual_stage_late_DYE
end RR1296D4B2ActualStartLateDYE
