import RR1296D4B2ActualStartGeometryKernelNorm
import RR1296D4B2ActualKernelGeometryWithPolys
import RR1296D4B2ActualTopGuardFromNorm
import RR1296D4B2ActualStartNineGRoots
import RR1296D4B2ActualStartNormQFromActual
import RR1296D4B2ActualOutQAllFive
namespace RR1296D4B2ActualStartGeometryBeforeKernel
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration D6Tag1ActualCRT AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6ActualIntegerAllInputs AtlasD6ActualFinalPoly RR1296D4B2ActualStartGeometryLate RR1296D4B2ActualStartAfterLateTerminal RR1296D4B2ActualOutQAllFive RR1296D4B2ActualIdealIndex RR1296D4B2ActualTargetInterpolation GammaActualUpperCRT RR1296D4B2ActualStartGeometryKernelNorm RR1296D4B2ActualKernelGeometryWithPolys RR1296D4B2ActualSupportSameRaw RR1296D4B2ActualStartH4RawLocality RR1296D4B2ActualProjectedKernelRawReverse D6ActualProjectedTagOne D6ActualVmat D6Tag1ActualBasisPort D6Tag1ActualBasis D6Tag1CenteredPhysical D6Tag1PhysicalVmat AtlasD6ActualLowerBank GammaActualFixedBasis D6LiteralTapes Matrix RR1296D4B2ActualTopGuardFromNorm RR1296D4B2ActualStartSupportGeometry RR1296D4B2ActualStartProjectionGeometry RR1296D4B2ActualStartNineGRoots RR1296D4B2ActualStartNormQFromActual
set_option maxHeartbeats 1500000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_geometry_before_kernel (p:ℕ)[Fact p.Prime](h6:(6:ZMod p)≠0)(s:Start ℤ)(hqs:s.q=p)(hs:mapStart φ s=Qstart s.raw)
 (h137:s.raw 137*s.b+s.raw 138*s.q=1)(h139:s.raw 139+s.raw 140*s.q=1)
 (hLower:lower one s.raw s.q (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num)=one)
 (cL:Fin 18→ℤ)(cR:Fin 6→ℤ)
 (hdet:(((projectedLeft (actualV one s.raw s.q s.pts (u s one) (ii s one))).map (fun p=>p.num)).det:ZMod p)≠0)
 (hker:(Int.castRingHom (ZMod p)).mapMatrix ((projectedLeft (actualV one s.raw s.q s.pts (u s one) (ii s one))).map (fun p=>p.num))*ᵥ(fun j=>(cL j:ZMod p))+
 ((projectedRight (actualV one s.raw s.q s.pts (u s one) (ii s one))).map (fun r=>(r.num:ZMod p)))*ᵥ(fun j=>(cR j:ZMod p))=0)
 (hSup:∀j:Fin 4,((sup s j one).num:ZMod p)≠0)
 (A B C0:(ZMod p)[X])
 (hABC:let c:=fixedStart ((u s one).num:ZMod p) ((ii s one).num:ZMod p) sourceBasis (fun j=>((Sum.elim cL cR (col.symm j):ℤ):ZMod p))
 A=polyOf (fun j:Fin 12=>c ⟨j.val,by omega⟩) ∧ B=polyOf (fun j:Fin 10=>c ⟨12+j.val,by omega⟩) ∧ C0=polyOf (fun j:Fin 8=>c ⟨22+j.val,by omega⟩))
 (h33:(GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P A B C0).coeff 33≠0)
 (x z t9:Fin 9→ZMod p)(hx:Function.Injective x)(ht9:Function.Injective t9)(hxt:∀j,x j=2+36*t9 j)
 (hP:∀j,(z j)^3=GammaActualLowerTerminal.P.eval (x j))
 (hSec:∀j,A.eval (x j)+B.eval (x j)*z j+C0.eval (x j)*(z j)^2=0)
 (hH:∀j,(pol (Int.castRingHom (ZMod p)) one (S4 s one).H).eval (x j)≠0)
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
 ∃v:Fin 364→ℤ,(∀k,k.val<175→v k=s.raw k)∧
 (outQ v).1=(n:ℚ)∧(outQ v).2.1=(H:ℚ)∧(outQ v).2.2.1=(S:ℚ)∧(outQ v).2.2.2.1=(Z:ℚ)∧(outQ v).2.2.2.2=(E:ℚ):=by
 obtain ⟨w,hp,Hstart,Hbank,HA,HB,HC⟩:=actual_start_kernel_geometry_polys p s hqs hs h137 h139 hLower cL cR hdet hker
 let S0:Start ℤ:={s with raw:=w}
 obtain ⟨hA,hB,hC⟩:=hABC
 have HA0:pol (Int.castRingHom (ZMod p)) one (aPack S0 one)=A:=HA.trans hA.symm
 have HB0:pol (Int.castRingHom (ZMod p)) one (bPack S0 one)=B:=HB.trans hB.symm
 have HC0:pol (Int.castRingHom (ZMod p)) one (cPack S0 one)=C0:=HC.trans hC.symm
 have hSup0:∀j:Fin 4,((sup S0 j one).num:ZMod p)≠0:=by
  intro j
  change ((sup {s with raw:=w} j one).num:ZMod p)≠0
  rw [sup_agree175 s w one hp j];exact hSup j
 have h33t:let ψ:=Int.castRingHom (ZMod p);(GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol ψ one (aPack S0 one)) (pol ψ one (bPack S0 one)) (pol ψ one (cPack S0 one))).coeff 33≠0:=by
  dsimp only
  rw [HA0,HB0,HC0];exact h33
 have hSec0:let ψ:=Int.castRingHom (ZMod p);∀j,(pol ψ one (aPack S0 one)).eval (x j)+(pol ψ one (bPack S0 one)).eval (x j)*z j+(pol ψ one (cPack S0 one)).eval (x j)*(z j)^2=0:=by
  dsimp only
  rw [HA0,HB0,HC0];exact hSec
 have hH0:∀j,(pol (Int.castRingHom (ZMod p)) one (S4 S0 one).H).eval (x j)≠0:=by
  change ∀j,(pol (Int.castRingHom (ZMod p)) one (S4 {s with raw:=w} one).H).eval (x j)≠0
  rw [H4_agree175 s w one hp];exact hH
 have hR0:∀j,((pol (Int.castRingHom (ZMod p)) one (bPack S0 one))^2-pol (Int.castRingHom (ZMod p)) one (aPack S0 one)*pol (Int.castRingHom (ZMod p)) one (cPack S0 one)).eval (x j)≠0:=by
  rw [HA0,HB0,HC0];exact hR
 obtain ⟨v,hv,H1,H2,H3,H4,H5⟩:=actual_start_geometry_kernel_norm p h6 S0 hqs Hstart Hbank hSup0 h33t x z t9 hx ht9 hxt hP hSec0 hH0 hR0 D Y g a hD hD9 hY hg hg11 ha hDt hYt hYg ha0 f hf hf33 hfEq n hn t y H S Z E hroot hgy hNorm hsum hS hZ hE
 exact ⟨v,fun k hk=>(hv k (by omega)).trans (hp k hk),H1,H2,H3,H4,H5⟩
#print axioms actual_start_geometry_before_kernel
end RR1296D4B2ActualStartGeometryBeforeKernel
