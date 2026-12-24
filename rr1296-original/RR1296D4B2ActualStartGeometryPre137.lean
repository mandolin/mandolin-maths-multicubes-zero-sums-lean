import RR1296D4B2ActualStartGeometryBeforeKernel
import RR1296D4B2ActualGeometryKernelGuard
import RR1296D4B2ActualGeometrySupportGuards
import RR1296D4B2ActualKernelGeometryWithPolys
import RR1296D4B2ActualTopGuardFromNorm
import RR1296D4B2ActualStartNineGRoots
import RR1296D4B2ActualStartNormQFromActual
import RR1296D4B2ActualOutQAllFive
namespace RR1296D4B2ActualStartGeometryPre137
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration D6Tag1ActualCRT AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6ActualIntegerAllInputs AtlasD6ActualFinalPoly RR1296D4B2ActualStartGeometryLate RR1296D4B2ActualStartAfterLateTerminal RR1296D4B2ActualOutQAllFive RR1296D4B2ActualIdealIndex RR1296D4B2ActualTargetInterpolation GammaActualUpperCRT RR1296D4B2ActualStartGeometryBeforeKernel RR1296D4B2ActualStartEarlyGeometry RR1296D4B2ActualGeometryPhysicalMatrix RR1296D4B2ActualGeometryKernelGuard RR1296D4B2ActualGeometrySupportGuards RR1296D4B2ActualGeometrySupportH RR1296D4B2ActualEarlyGeometryDZ D6Tag1ActualProjective RR1296D4B2ActualKernelGeometryWithPolys RR1296D4B2ActualSupportSameRaw RR1296D4B2ActualStartH4RawLocality RR1296D4B2ActualProjectedKernelRawReverse D6ActualProjectedTagOne D6ActualVmat D6Tag1ActualBasisPort D6Tag1ActualBasis D6Tag1CenteredPhysical D6Tag1PhysicalVmat AtlasD6ActualLowerBank GammaActualFixedBasis D6LiteralTapes Matrix RR1296D4B2ActualTopGuardFromNorm RR1296D4B2ActualStartSupportGeometry RR1296D4B2ActualStartProjectionGeometry RR1296D4B2ActualStartNineGRoots RR1296D4B2ActualStartNormQFromActual
set_option maxHeartbeats 1500000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_geometry_pre137 (p:ℕ)[Fact p.Prime](h6:(6:ZMod p)≠0)(s:Start ℤ)(hqs:s.q=p)(hs:mapStart φ s=Qstart s.raw)
 (u0 i0:ℤ)(hb:(s.b:ZMod p)≠0)(hu:(u0:ZMod p)*(s.b:ZMod p)=(s.bU:ZMod p))(hi:(i0:ZMod p)*(s.b:ZMod p)=(s.bI:ZMod p))
 (x4 y4:Fin 4→ℤ)
 (hz:∀j,(((band j:ℤ)*(s.pts.z j).num:ℤ):ZMod p)≠0)
 (hX:∀j,(x4 j:ZMod p)*(((band j:ℤ)*(s.pts.z j).num:ℤ):ZMod p)=((s.pts.x j).num:ZMod p))
 (hY4:∀j,(y4 j:ZMod p)*(((band j:ℤ)*(s.pts.z j).num:ℤ):ZMod p)=((s.pts.y j).num:ZMod p))
 (hy1:(y4 1:ZMod p)≠0)(hx2:(x4 2:ZMod p)≠0)(hy3p:((y4 3+2:ℤ):ZMod p)≠0)(hy3m:((y4 3-2:ℤ):ZMod p)≠0)
 (cL:Fin 18→ℤ)(cR:Fin 6→ℤ)
 (hdet:(left18 (geometryV (u0:ZMod p) (i0:ZMod p) (fun j=>(x4 j:ZMod p)) (fun j=>(y4 j:ZMod p)))).det≠0)
 (hker:let M:=geometryV (u0:ZMod p) (i0:ZMod p) (fun j=>(x4 j:ZMod p)) (fun j=>(y4 j:ZMod p))
 left18 M*ᵥ(fun j=>(cL j:ZMod p))+right6 M*ᵥ(fun j=>(cR j:ZMod p))=0)
 (h0c:∀j,IsCoprime (geometryH0 (u0:ZMod p)) (geometryD (fun j=>(y4 j:ZMod p)) j))
 (hpair:∀i j:Fin 4,i<j→IsCoprime (geometryD (fun j=>(y4 j:ZMod p)) i) (geometryD (fun j=>(y4 j:ZMod p)) j))
 (A B C0:(ZMod p)[X])
 (hABC:let c:=fixedStart (u0:ZMod p) (i0:ZMod p) sourceBasis (fun j=>((Sum.elim cL cR (col.symm j):ℤ):ZMod p))
 A=polyOf (fun j:Fin 12=>c ⟨j.val,by omega⟩) ∧ B=polyOf (fun j:Fin 10=>c ⟨12+j.val,by omega⟩) ∧ C0=polyOf (fun j:Fin 8=>c ⟨22+j.val,by omega⟩))
 (h33:(GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P A B C0).coeff 33≠0)
 (x z t9:Fin 9→ZMod p)(hx:Function.Injective x)(ht9:Function.Injective t9)(hxt:∀j,x j=2+36*t9 j)
 (hP:∀j,(z j)^3=GammaActualLowerTerminal.P.eval (x j))
 (hSec:∀j,A.eval (x j)+B.eval (x j)*z j+C0.eval (x j)*(z j)^2=0)
  (hH:let Y:=fun j=>(y4 j:ZMod p);∀j,(geometryH0 (u0:ZMod p)*geometryD Y 0*geometryD Y 1*geometryD Y 2*geometryD Y 3).eval (x j)≠0)
 (hR:∀j,(B^2-A*C0).eval (x j)≠0)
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
 ∃v:Fin 364→ℤ,(∀k,k.val<137→v k=s.raw k)∧
 (outQ v).1=(n:ℚ)∧(outQ v).2.1=(H:ℚ)∧(outQ v).2.2.1=(S:ℚ)∧(outQ v).2.2.2.1=(Z:ℚ)∧(outQ v).2.2.2.2=(E:ℚ):=by
 obtain ⟨w,hp,Hstart,H137,H139,Hlower,Hu,Hi,Hxy⟩:=actual_start_early_geometry p s hqs hs u0 i0 hb hu hi x4 y4 hz hX hY4 hy1 hx2 hy3p hy3m
 let S0:Start ℤ:={s with raw:=w}
 let X4:=fun j=>(x4 j:ZMod p)
 let Y4:=fun j=>(y4 j:ZMod p)
 have HU:((u S0 one).num:ZMod p)=(u0:ZMod p):=congrArg (fun a:ℤ=>(a:ZMod p)) Hu
 have HI:((ii S0 one).num:ZMod p)=(i0:ZMod p):=congrArg (fun a:ℤ=>(a:ZMod p)) Hi
 have HX:∀j,((projective one S0.raw S0.q j (S0.pts.x j) (S0.pts.y j) (S0.pts.z j) (S0.pts.E j)).1.num:ZMod p)=X4 j:=fun j=>congrArg (fun a:ℤ=>(a:ZMod p)) (Hxy j).1
 have HY:∀j,((projective one S0.raw S0.q j (S0.pts.x j) (S0.pts.y j) (S0.pts.z j) (S0.pts.E j)).2.1.num:ZMod p)=Y4 j:=fun j=>congrArg (fun a:ℤ=>(a:ZMod p)) (Hxy j).2
 have HV:=actual_early_geometryV p S0 hqs Hstart Hlower _ _ HU HI X4 Y4 HX HY
 obtain ⟨Hdet,Hker⟩:=actual_geometry_kernel_guard p S0 (u0:ZMod p) (i0:ZMod p) X4 Y4 HV cL cR hdet hker
 obtain ⟨HD,_⟩:=actual_early_DZ_geometry p S0 hqs Hstart Hlower X4 Y4 HX HY
 obtain ⟨Hsup,HH⟩:=actual_geometry_support_guards p S0 (u0:ZMod p) Y4 HU HD h0c hpair
 have HABC:let c:=fixedStart ((u S0 one).num:ZMod p) ((ii S0 one).num:ZMod p) sourceBasis (fun j=>((Sum.elim cL cR (col.symm j):ℤ):ZMod p))
  A=polyOf (fun j:Fin 12=>c ⟨j.val,by omega⟩) ∧ B=polyOf (fun j:Fin 10=>c ⟨12+j.val,by omega⟩) ∧ C0=polyOf (fun j:Fin 8=>c ⟨22+j.val,by omega⟩):=by
  dsimp only;rw [HU,HI];exact hABC
 have hH0:∀j,(pol (Int.castRingHom (ZMod p)) one (S4 S0 one).H).eval (x j)≠0:=by rw [HH];exact hH
 obtain ⟨v,hv,H1,H2,H3,H4,H5⟩:=actual_start_geometry_before_kernel p h6 S0 hqs Hstart H137 H139 Hlower cL cR Hdet Hker Hsup A B C0 HABC h33 x z t9 hx ht9 hxt hP hSec hH0 hR D Y g a hD hD9 hY hg hg11 ha hDt hYt hYg ha0 f hf hf33 hfEq n hn t y H S Z E hroot hgy hNorm hsum hS hZ hE
 exact ⟨v,fun k hk=>(hv k (by omega)).trans (hp k hk),H1,H2,H3,H4,H5⟩
#print axioms actual_start_geometry_pre137
end RR1296D4B2ActualStartGeometryPre137

