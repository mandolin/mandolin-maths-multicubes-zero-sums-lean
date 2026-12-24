import RR1296D4B2ActualStartGeometryFromKernel
import RR1296D4B2ActualTopGuardFromNorm
import RR1296D4B2ActualStartNineGRoots
import RR1296D4B2ActualStartNormQFromActual
import RR1296D4B2ActualOutQAllFive
namespace RR1296D4B2ActualStartGeometryKernelNorm
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration D6Tag1ActualCRT AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6ActualIntegerAllInputs AtlasD6ActualFinalPoly RR1296D4B2ActualStartGeometryLate RR1296D4B2ActualStartAfterLateTerminal RR1296D4B2ActualOutQAllFive RR1296D4B2ActualIdealIndex RR1296D4B2ActualTargetInterpolation GammaActualUpperCRT RR1296D4B2ActualStartGeometryFromSupport RR1296D4B2ActualTopGuardFromNorm RR1296D4B2ActualStartSupportGeometry RR1296D4B2ActualStartProjectionGeometry RR1296D4B2ActualStartNineGRoots RR1296D4B2ActualStartNormQFromActual
set_option maxHeartbeats 1500000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_geometry_kernel_norm (p:ℕ)[Fact p.Prime](h6:(6:ZMod p)≠0)(s:Start ℤ)(hqs:s.q=p)(hs:mapStart φ s=Qstart s.raw)
 (hB:dbank s one=one)(hSup:∀j:Fin 4,((sup s j one).num:ZMod p)≠0)
  (h33:let ψ:=Int.castRingHom (ZMod p);(GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol ψ one (aPack s one)) (pol ψ one (bPack s one)) (pol ψ one (cPack s one))).coeff 33≠0)
 (x z t9:Fin 9→ZMod p)(hx:Function.Injective x)(ht9:Function.Injective t9)(hxt:∀j,x j=2+36*t9 j)
 (hP:∀j,(z j)^3=GammaActualLowerTerminal.P.eval (x j))
 (hSec:let ψ:=Int.castRingHom (ZMod p);∀j,(pol ψ one (aPack s one)).eval (x j)+(pol ψ one (bPack s one)).eval (x j)*z j+(pol ψ one (cPack s one)).eval (x j)*(z j)^2=0)
 (hH:∀j,(pol (Int.castRingHom (ZMod p)) one (S4 s one).H).eval (x j)≠0)
 (hR:∀j,((pol (Int.castRingHom (ZMod p)) one (bPack s one))^2-
 pol (Int.castRingHom (ZMod p)) one (aPack s one)*pol (Int.castRingHom (ZMod p)) one (cPack s one)).eval (x j)≠0)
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
 ∃v:Fin 364→ℤ,(∀k,k.val<207→v k=s.raw k)∧
 (outQ v).1=(n:ℚ)∧(outQ v).2.1=(H:ℚ)∧(outQ v).2.2.1=(S:ℚ)∧(outQ v).2.2.2.1=(Z:ℚ)∧(outQ v).2.2.2.2=(E:ℚ):=by
 obtain ⟨w,hp,Hstart,Hbank,HDp,Ha,HA,HB,HC,HG,HH,_⟩:=actual_start_support_geometry p s hqs hs hB hSup
 let S0:Start ℤ:={s with raw:=w}
 have h33t:let ψ:=Int.castRingHom (ZMod p);(GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol ψ one (aPack S0 one)) (pol ψ one (bPack S0 one)) (pol ψ one (cPack S0 one))).coeff 33≠0:=by
  dsimp only
  change (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol (Int.castRingHom (ZMod p)) one (aPack {s with raw:=w} one)) (pol (Int.castRingHom (ZMod p)) one (bPack {s with raw:=w} one)) (pol (Int.castRingHom (ZMod p)) one (cPack {s with raw:=w} one))).coeff 33≠0
  rw [HA,HB,HC];exact h33
 have Hnorm:=actual_start_normQ_from_actual S0 Hstart Hbank HDp
 have hl0:=actual_top_guard_from_norm p h6 S0 hqs Hnorm h33t
 have hSec0:let ψ:=Int.castRingHom (ZMod p);∀j,(pol ψ one (aPack S0 one)).eval (x j)+(pol ψ one (bPack S0 one)).eval (x j)*z j+(pol ψ one (cPack S0 one)).eval (x j)*(z j)^2=0:=by
  dsimp only
  change ∀j,(pol (Int.castRingHom (ZMod p)) one (aPack {s with raw:=w} one)).eval (x j)+(pol (Int.castRingHom (ZMod p)) one (bPack {s with raw:=w} one)).eval (x j)*z j+(pol (Int.castRingHom (ZMod p)) one (cPack {s with raw:=w} one)).eval (x j)*(z j)^2=0
  rw [HA,HB,HC];exact hSec
 have hH0:∀j,(pol (Int.castRingHom (ZMod p)) one (S4 S0 one).H).eval (x j)≠0:=by
  change ∀j,(pol (Int.castRingHom (ZMod p)) one (S4 {s with raw:=w} one).H).eval (x j)≠0
  rw [HH];exact hH
 have hR0:∀j,((pol (Int.castRingHom (ZMod p)) one (bPack S0 one))^2-pol (Int.castRingHom (ZMod p)) one (aPack S0 one)*pol (Int.castRingHom (ZMod p)) one (cPack S0 one)).eval (x j)≠0:=by
  change ∀j,((pol (Int.castRingHom (ZMod p)) one (bPack {s with raw:=w} one))^2-pol (Int.castRingHom (ZMod p)) one (aPack {s with raw:=w} one)*pol (Int.castRingHom (ZMod p)) one (cPack {s with raw:=w} one)).eval (x j)≠0
  rw [HA,HB,HC];exact hR
 obtain ⟨v,hv,H1,H2,H3,H4,H5⟩:=actual_start_geometry_from_support p h6 S0 hqs Hstart Hbank HDp hl0 x z t9 hx ht9 hxt hP hSec0 hH0 hR0 D Y g a hD hD9 hY hg hg11 ha hDt hYt hYg ha0 f hf hf33 hfEq n hn t y H S Z E hroot hgy hNorm hsum hS hZ hE
 exact ⟨v,fun k hk=>(hv k (by omega)).trans (hp k hk),H1,H2,H3,H4,H5⟩
#print axioms actual_start_geometry_kernel_norm
end RR1296D4B2ActualStartGeometryKernelNorm

