import RR1296D4B2ActualStartLatePreserve
import RR1296D4B2ActualTag1OutQBinding
import RR1296D4B2ActualNineRootRemainder
namespace RR1296D4B2ActualStartAfterLateTerminal
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration D6Tag1ActualCRT AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6ActualIntegerAllInputs AtlasD6ActualFinalPoly RR1296D4B2ActualStartLatePreserve RR1296D4B2ActualStartTerminal RR1296D4B2ActualTag1OutQBinding RR1296D4B2ActualNineRootRemainder RR1296D4B2ActualIdealIndex RR1296D4B2ActualTargetInterpolation GammaActualUpperCRT
set_option maxHeartbeats 1700000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_late_to_terminal (p:ℕ)[Fact p.Prime](s:Start ℤ)(hqs:s.q=p)(hs:mapStart φ s=Qstart s.raw)
 (hDp:dpFull s one=one)
 (h215:s.raw 215*(lead215 (g4 s one)).num+s.raw 216*s.q=1)
 (h217:s.raw 217+s.raw 218*s.q=1)(h228:s.raw 228*(proj s one).num+s.raw 229*s.q=1)(h230:s.raw 230+s.raw 231*s.q=1)
 (w:Fin 364→ℤ)(hp:∀k,k.val<241→w k=s.raw k)(h241:w 241+w 242*s.q=1)(h252:w 252+w 253*s.q=1)
 (D Y e g a:ℤ[X])(hD:D.Monic)(hD9:D.natDegree=9)(hg:g.Monic)(hg11:g.natDegree=11)(ha:a.natDegree<33)
 (hY:(Y^3-targetP)%ₘ D=C s.q*e)
 (hld:let t:Start ℤ:={s with raw:=w};bankPoly φ one (lateDD one w t.q (g4 t one) false)=D.map φ)
 (hly:let t:Start ℤ:={s with raw:=w};bankPoly φ one (lateY one w t.q (g4 t one) false (aPack t one) (bPack t one) (cPack t one))=Y.map φ)
 (hle:let t:Start ℤ:={s with raw:=w};bankPoly φ one (lateE one w t.q (g4 t one) false (aPack t one) (bPack t one) (cPack t one) (S4 t one).H (S4 t one).err)=e.map φ)
 (t9:Fin 9→ZMod p)(ht9:Function.Injective t9)
 (hDt:∀j,(D.map (Int.castRingHom (ZMod p))).eval (t9 j)=0)
 (hYg:∀j,(Y.map (Int.castRingHom (ZMod p))).eval (t9 j)=(g.map (Int.castRingHom (ZMod p))).eval (t9 j))
 (ha0:∀j,(a.map (Int.castRingHom (ZMod p))).eval (t9 j)=0)
 (f:ℤ[X])(hf:f.Monic)(hf33:f.natDegree=33)(hfEq:f=g^3-targetP)
 (n:ℕ)(hn:0<n)(t y H S Z:ℤ)(hroot:(n:ℤ)∣f.eval t)(hgy:((g.eval t:ℤ):ZMod n)=(y:ZMod n))
 (hNorm:Algebra.norm ℤ (AdjoinRoot.mk f a)=(n:ℤ)*s.q^9)
 (hsum:Ideal.span ({AdjoinRoot.mk f a}:Set (AdjoinRoot f))⊔Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))=sourceIdeal f n t)
 (hS:(S:ZMod n)=(H:ZMod n)*(1+18*(t:ZMod n)))(hZ:(Z:ZMod n)=3*(H:ZMod n)^2*(y:ZMod n)):
 ∃v:Fin 364→ℤ,(∀k,k.val<241→v k=s.raw k)∧
 (outQ v).1=(n:ℚ)∧(outQ v).2.1=(H:ℚ)∧(outQ v).2.2.1=(S:ℚ)∧(outQ v).2.2.2.1=(Z:ℚ):=by
 obtain ⟨Tg,Ta,hTg,hTa,hgR,haR,harem⟩:=actual_nine_root_upper_tails p D Y g a hD hD9 t9 ht9 hDt hYg ha0
 rw [←hqs] at hgR haR harem
 obtain ⟨Hstart,HDp,H215,H217,H228,H230⟩:=actual_start_roots_after241 s w hp hs hDp h215 h217 h228 h230
 have hq:s.q≠0:=by rw [hqs]; exact_mod_cast (Fact.out:p.Prime).ne_zero
 let sw:Start ℤ:={s with raw:=w}
 obtain ⟨v,hv,hsV,hb,ho⟩:=actual_start_terminal sw Hstart hq HDp H215 H217 H228 H230 h241 h252 D Y e g a Tg Ta hld hly hle hD hD9 hg hg11 ha hTg hTa hgR haR harem hY f hf hf33 hfEq n hn t y H S Z hroot hgy hNorm hsum hS hZ
 refine ⟨v,fun k hk=>(hv k (by omega)).trans (hp k hk),?_⟩
 exact actual_outQ_original {sw with raw:=v} v hsV (n:ℤ) H S Z ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
#print axioms actual_start_late_to_terminal
end RR1296D4B2ActualStartAfterLateTerminal
