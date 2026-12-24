import RR1296D4B2ActualGeometryAffineTargets
import RR1296D4B2ActualStartFoldNorm
namespace RR1296D4B2ActualGeometrySectionRoots
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6LiteralTapes D6Tag1PhysicalOrchestration
set_option maxHeartbeats 1200000
lemma section_norm_projection {K:Type*}[CommRing K](A B C0 P z:K)(hz:z^3=P)(h:A+B*z+C0*z^2=0):
 A^3+P*(B^3+P*C0^3)-3*P*A*B*C0=0 ∧ z*(B^2-A*C0)=P*C0^2-A*B:=by
 rw [←hz]
 constructor
 · have H:A^3+(z^3)*(B^3+(z^3)*C0^3)-3*(z^3)*A*B*C0=(A+B*z+C0*z^2)*(A^2+(B*z)^2+(C0*z^2)^2-A*B*z-A*C0*z^2-B*C0*z^3):=by ring
   rw [H,h,zero_mul]
 · have H:(A+B*z+C0*z^2)*(B-C0*z)=A*B+z*(B^2-A*C0)-C0^2*z^3:=by ring
   rw [h,zero_mul] at H
   linear_combination -H
lemma actual_norm_geometry_roots {K:Type*}[Field K](A B C0 H G:K[X])(x z:K)
 (hP:z^3=GammaActualLowerTerminal.P.eval x)
 (hSec:A.eval x+B.eval x*z+C0.eval x*z^2=0)
 (hN:GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P A B C0=H*G)
 (hH:H.eval x≠0):
 G.eval x=0 ∧ z*((B^2-A*C0).eval x)=(GammaActualLowerTerminal.P*C0^2-A*B).eval x:=by
 have H0:=section_norm_projection (A.eval x) (B.eval x) (C0.eval x) (GammaActualLowerTerminal.P.eval x) z hP hSec
 have N0:=congrArg (fun f:K[X]=>f.eval x) hN
 simp only [GammaActualActiveFloor.norm3,eval_add,eval_sub,eval_mul,eval_pow,eval_ofNat] at N0
 rw [H0.1] at N0
 refine ⟨(mul_eq_zero.mp N0.symm).resolve_left hH,?_⟩
 simpa only [eval_sub,eval_mul,eval_pow] using H0.2
lemma actual_modq_stage_geometry_roots (p:ℕ)[Fact p.Prime](st:Stage ℤ 25 10 34)(A:Fin 12→Port (Fin 364) ℤ)(B:Fin 10→Port (Fin 364) ℤ)(C0:Fin 8→Port (Fin 364) ℤ)(x z:ZMod p)
 (hR:let φ:=Int.castRingHom (ZMod p);residual φ (fun _=>1) (p:ℤ) (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ (fun _=>1) A) (pol φ (fun _=>1) B) (pol φ (fun _=>1) C0)) st)
 (hP:z^3=GammaActualLowerTerminal.P.eval x)
 (hSec:let φ:=Int.castRingHom (ZMod p);(pol φ (fun _=>1) A).eval x+(pol φ (fun _=>1) B).eval x*z+(pol φ (fun _=>1) C0).eval x*z^2=0)
 (hH:(pol (Int.castRingHom (ZMod p)) (fun _=>1) st.H).eval x≠0):
 let φ:=Int.castRingHom (ZMod p)
 (pol φ (fun _=>1) st.G).eval x=0 ∧
 z*(((pol φ (fun _=>1) B)^2-pol φ (fun _=>1) A*pol φ (fun _=>1) C0).eval x)=
 (GammaActualLowerTerminal.P*(pol φ (fun _=>1) C0)^2-pol φ (fun _=>1) A*pol φ (fun _=>1) B).eval x:=by
 dsimp only at hR hSec ⊢
 unfold D6Tag1PhysicalOrchestration.residual at hR
 have hq:(Int.castRingHom (ZMod p)) (p:ℤ)=0:=by simp
 rw [hq,map_zero,zero_mul,add_zero] at hR
 exact actual_norm_geometry_roots _ _ _ _ _ x z hP hSec hR hH
#print axioms actual_modq_stage_geometry_roots
end RR1296D4B2ActualGeometrySectionRoots
