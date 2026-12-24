import RR1296D4B2ActualStartAfterLateTerminal
import RR1296D4B2ActualOutQAllFive
namespace RR1296D4B2ActualStartGeometryFull
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration D6Tag1ActualCRT AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6ActualIntegerAllInputs AtlasD6ActualFinalPoly RR1296D4B2ActualStartGeometryLate RR1296D4B2ActualStartAfterLateTerminal RR1296D4B2ActualOutQAllFive RR1296D4B2ActualIdealIndex RR1296D4B2ActualTargetInterpolation GammaActualUpperCRT
set_option maxHeartbeats 1500000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_geometry_full (p:ℕ)[Fact p.Prime](h6:(6:ZMod p)≠0)(s:Start ℤ)(hqs:s.q=p)(hs:mapStart φ s=Qstart s.raw)
 (hDp:dpFull s one=one)
 (h215:s.raw 215*(lead215 (g4 s one)).num+s.raw 216*s.q=1)
 (h217:s.raw 217+s.raw 218*s.q=1)(h228:s.raw 228*(proj s one).num+s.raw 229*s.q=1)(h230:s.raw 230+s.raw 231*s.q=1)
 (hN:residual φ one s.q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ one (aPack s one)) (pol φ one (bPack s one)) (pol φ one (cPack s one))) (S4 s one))
 (x z t9:Fin 9→ZMod p)(hx:Function.Injective x)(ht9:Function.Injective t9)(hxt:∀j,x j=2+36*t9 j)
 (hP:∀j,(z j)^3=GammaActualLowerTerminal.P.eval (x j))
 (hSec:let ψ:=Int.castRingHom (ZMod p);∀j,(pol ψ one (aPack s one)).eval (x j)+(pol ψ one (bPack s one)).eval (x j)*z j+(pol ψ one (cPack s one)).eval (x j)*(z j)^2=0)
 (hH:∀j,(pol (Int.castRingHom (ZMod p)) one (S4 s one).H).eval (x j)≠0)
 (D Y g a:ℤ[X])(hD:D.Monic)(hD9:D.natDegree=9)(hY:Y.natDegree<9)(hg:g.Monic)(hg11:g.natDegree=11)(ha:a.natDegree<33)
 (hDt:∀j,(D.map (Int.castRingHom (ZMod p))).eval (t9 j)=0)
 (hYt:∀j,(Y.map (Int.castRingHom (ZMod p))).eval (t9 j)=81*((6:ZMod p)⁻¹)^5*z j)
 (hYg:∀j,(Y.map (Int.castRingHom (ZMod p))).eval (t9 j)=(g.map (Int.castRingHom (ZMod p))).eval (t9 j))
 (ha0:∀j,(a.map (Int.castRingHom (ZMod p))).eval (t9 j)=0)
 (f:ℤ[X])(hf:f.Monic)(hf33:f.natDegree=33)(hfEq:f=g^3-targetP)
 (n:ℕ)(hn:0<n)(t y H S Z E:ℤ)(hroot:(n:ℤ)∣f.eval t)(hgy:((g.eval t:ℤ):ZMod n)=(y:ZMod n))
 (hNorm:Algebra.norm ℤ (AdjoinRoot.mk f a)=(n:ℤ)*s.q^9)
 (hsum:Ideal.span ({AdjoinRoot.mk f a}:Set (AdjoinRoot f))⊔Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))=sourceIdeal f n t)
 (hS:(S:ZMod n)=(H:ZMod n)*(1+18*(t:ZMod n)))(hZ:(Z:ZMod n)=3*(H:ZMod n)^2*(y:ZMod n))
 (hE:4*Z^3-S^6+H^6=(n:ℤ)*E):
 ∃v:Fin 364→ℤ,(∀k,k.val<241→v k=s.raw k)∧
 (outQ v).1=(n:ℚ)∧(outQ v).2.1=(H:ℚ)∧(outQ v).2.2.1=(S:ℚ)∧(outQ v).2.2.2.1=(Z:ℚ)∧(outQ v).2.2.2.2=(E:ℚ):=by
 obtain ⟨e,he,HE,w,hp,h241,h252,HD,HY,He⟩:=actual_start_geometry_late p h6 s hqs h215 h217 h228 h230 hN x z t9 hx ht9 hxt hP hSec hH D Y hD hD9 hY hDt hYt
 obtain ⟨v,hv,hN',hH',hS',hZ'⟩:=actual_start_late_to_terminal p s hqs hs hDp h215 h217 h228 h230 w hp h241 h252 D Y e g a hD hD9 hg hg11 ha HE HD HY He t9 ht9 hDt hYg ha0 f hf hf33 hfEq n hn t y H S Z hroot hgy hNorm hsum hS hZ
 refine ⟨v,hv,hN',hH',hS',hZ',?_⟩
 exact actual_outQ_E_exact v (n:ℤ) H S Z E (by exact_mod_cast hn.ne') hN' hH' hS' hZ' hE
#print axioms actual_start_geometry_full
end RR1296D4B2ActualStartGeometryFull
