import RR1296D4B2ActualPhysicalUpperTerminal
import RR1296D4B2ActualStartTerminalGlue
import RR1296D4B2ActualStartNeutralLatePorts
import RR1296D4B2ActualStartPreservation
namespace RR1296D4B2ActualStartTerminal
open RR1296D4B2ActualStartTerminalGlue Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualCRT D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6ActualFinalPoly AtlasD6ActualIntStart AtlasD6ActualIntegerAllInputs RR1296D4B2ActualStartPatchBank RR1296D4B2ActualStartNeutralLatePorts RR1296D4B2ActualPhysicalUpperTerminal RR1296D4B2ActualIdealIndex RR1296D4B2ActualTargetInterpolation GammaActualUpperCRT RR1296D4B2ActualStartPreservation
set_option maxHeartbeats 1600000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_terminal (s:Start ℤ)(hS0:mapStart φ s=Qstart s.raw)(hq:s.q≠0)
 (hDp:dpFull s one=one)
 (h215:s.raw 215*(lead215 (g4 s one)).num+s.raw 216*s.q=1)
 (h217:s.raw 217+s.raw 218*s.q=1)(h228:s.raw 228*(proj s one).num+s.raw 229*s.q=1)
 (h230:s.raw 230+s.raw 231*s.q=1)(h241:s.raw 241+s.raw 242*s.q=1)(h252:s.raw 252+s.raw 253*s.q=1)
 (D Y e g a Tg Ta:ℤ[X])
 (hld:bankPoly φ one (lateDD one s.raw s.q (g4 s one) false)=D.map φ)
 (hly:bankPoly φ one (lateY one s.raw s.q (g4 s one) false (aPack s one) (bPack s one) (cPack s one))=Y.map φ)
 (hle:bankPoly φ one (lateE one s.raw s.q (g4 s one) false (aPack s one) (bPack s one) (cPack s one) (S4 s one).H (S4 s one).err)=e.map φ)
 (hD:D.Monic)(hD9:D.natDegree=9)(hg:g.Monic)(hg11:g.natDegree=11)(ha:a.natDegree<33)(hTg:Tg.natDegree<9)(hTa:Ta.natDegree<9)
 (hgR:g+(Y-g)%ₘ D+C s.q*Tg=g)(haR:a-a%ₘ D+C s.q*Ta=a)(harem:a%ₘ D=C s.q*Ta)
 (hY:(Y^3-targetP)%ₘ D=C s.q*e)
 (f:ℤ[X])(hf:f.Monic)(hf33:f.natDegree=33)(hfEq:f=g^3-targetP)
 (n:ℕ)(hn:0<n)(t y H S Z:ℤ)(hroot:(n:ℤ)∣f.eval t)(hgy:((g.eval t:ℤ):ZMod n)=(y:ZMod n))
 (hNorm:Algebra.norm ℤ (AdjoinRoot.mk f a)=(n:ℤ)*s.q^9)
 (hsum:Ideal.span ({AdjoinRoot.mk f a}:Set (AdjoinRoot f))⊔Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))=sourceIdeal f n t)
 (hS:(S:ZMod n)=(H:ZMod n)*(1+18*(t:ZMod n)))(hZ:(Z:ZMod n)=3*(H:ZMod n)^2*(y:ZMod n)):
 ∃w:Fin 364→ℤ,(∀k,k.val<263→w k=s.raw k)∧
 mapStart φ {s with raw:=w}=Qstart w∧
 AtlasD6UniversalBank.bank {s with raw:=w}=one∧
 (let o:=out {s with raw:=w}
 o.1=(n:ℤ)∧o.2.1=H∧o.2.2.1=S∧o.2.2.2.1=Z):=by
 obtain ⟨w,hp,h274,h275,ho⟩:=physical_terminal s.raw s.q hq (lateDD one s.raw s.q (g4 s one) false) (lateY one s.raw s.q (g4 s one) false (aPack s one) (bPack s one) (cPack s one)) (lateE one s.raw s.q (g4 s one) false (aPack s one) (bPack s one) (cPack s one) (S4 s one).H (S4 s one).err) D Y e g a Tg Ta hld hly hle hD hD9 hg hg11 ha hTg hTa hgR haR harem hY f hf hf33 hfEq n hn t y H S Z hroot hgy hNorm hsum hS hZ
 obtain ⟨Hs,hb,Ho⟩:=start_terminal_glue s hS0 hDp h215 h217 h228 h230 h241 h252 w hp h274 h275
 refine ⟨w,hp,Hs,hb,?_⟩
 try dsimp only
 rw [Ho]
 exact ho
#print axioms actual_start_terminal
end RR1296D4B2ActualStartTerminal
