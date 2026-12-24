import RR1296D4B2ActualLateErrorSupply
import RR1296D4B2ActualStartLateDYE
import RR1296D4B2ActualStartTerminal
namespace RR1296D4B2ActualStartGeometryLate
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalComp36 D6LiteralTapes D6LiteralAdjMV D6Tag1PhysicalOrchestration D6Tag1ActualCRT AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage RR1296D4B2ActualStageRawLocality RR1296D4B2ActualGeometryNineToLate RR1296D4B2ActualLateErrorSupply RR1296D4B2ActualStartLateDYE RR1296D4B2ActualTargetInterpolation
set_option maxHeartbeats 1600000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_geometry_late (p:ℕ)[Fact p.Prime](h6:(6:ZMod p)≠0)(s:Start ℤ)(hqs:s.q=p)
 (h215:s.raw 215*(lead215 (g4 s one)).num+s.raw 216*s.q=1)
 (h217:s.raw 217+s.raw 218*s.q=1)(h228:s.raw 228*(proj s one).num+s.raw 229*s.q=1)(h230:s.raw 230+s.raw 231*s.q=1)
 (hN:residual φ one s.q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ one (aPack s one)) (pol φ one (bPack s one)) (pol φ one (cPack s one))) (S4 s one))
 (x z t:Fin 9→ZMod p)(hx:Function.Injective x)(ht:Function.Injective t)(hxt:∀j,x j=2+36*t j)
 (hP:∀j,(z j)^3=GammaActualLowerTerminal.P.eval (x j))
 (hSec:let ψ:=Int.castRingHom (ZMod p);∀j,(pol ψ one (aPack s one)).eval (x j)+(pol ψ one (bPack s one)).eval (x j)*z j+(pol ψ one (cPack s one)).eval (x j)*(z j)^2=0)
 (hH:∀j,(pol (Int.castRingHom (ZMod p)) one (S4 s one).H).eval (x j)≠0)
 (D Y:ℤ[X])(hD:D.Monic)(hD9:D.natDegree=9)(hY:Y.natDegree<9)
 (hDt:∀j,(D.map (Int.castRingHom (ZMod p))).eval (t j)=0)
 (hYt:∀j,(Y.map (Int.castRingHom (ZMod p))).eval (t j)=81*((6:ZMod p)⁻¹)^5*z j):
 ∃e:ℤ[X],e.natDegree<9∧(Y^3-targetP)%ₘ D=C s.q*e∧
 ∃w:Fin 364→ℤ,(∀k,k.val<241→w k=s.raw k)∧w 241+w 242*s.q=1∧w 252+w 253*s.q=1∧
 (let t:Start ℤ:={s with raw:=w}
 bankPoly φ one (lateDD one w t.q (g4 t one) false)=D.map φ ∧
 bankPoly φ one (lateY one w t.q (g4 t one) false (aPack t one) (bPack t one) (cPack t one))=Y.map φ ∧
 bankPoly φ one (lateE one w t.q (g4 t one) false (aPack t one) (bPack t one) (cPack t one) (S4 t one).H (S4 t one).err)=e.map φ):=by
 have hp: p≠0:=(Fact.out : p.Prime).ne_zero
 have HN:=hN
 rw [hqs] at HN
 have H215:=h215
 have H217:=h217
 have H228:=h228
 have H230:=h230
 unfold proj at H228
 rw [hqs] at H215 H217 H228 H230
 have hG:(S4 s one).G=g4 s one:=stageG_eq_g4 s one
 rw [←hG] at H215 H228
 obtain ⟨HD,HY⟩:=actual_geometry_nine_to_late p h6 s.raw (S4 s one) (aPack s one) (bPack s one) (cPack s one) H215 H217 H228 H230 HN x z t hx ht hxt hP hSec hH D Y hD hD9 hY hDt hYt
 rw [hG,←hqs] at HD HY
 obtain ⟨e,he,HE⟩:=actual_late_error_supply p h6 D Y hD hD9 x z t ht hxt hP hDt hYt
 have Hq:=congrArg (Polynomial.map φ) HE
 rw [map_modByMonic φ hD,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_C] at Hq
 have Htarget:(targetP:ℤ[X]).map φ=GammaActualUpperPE.Pe (1:ℚ):=by simp [targetP,GammaActualUpperPE.Pe,Polynomial.C_ofNat]
 rw [Htarget] at Hq
 have HH:(Y.map φ ^3-GammaActualUpperPE.Pe (1:ℚ))%ₘ(D.map φ)=C (p:ℚ)*(e.map φ):=by simpa using Hq
 refine ⟨e,he,?_,?_⟩
 · rwa [hqs]
 exact actual_stage_late_DYE s p hp hqs (D.map φ) (Y.map φ) (e.map φ) D Y hD hD9 hY rfl rfl HD HY h215 h217 h228 h230 hN HH
#print axioms actual_start_geometry_late
end RR1296D4B2ActualStartGeometryLate
