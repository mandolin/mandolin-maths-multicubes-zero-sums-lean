import RR1296D4B2ActualNineTargetResidues
import RR1296D4B2ActualGeometryAffineRescale
namespace RR1296D4B2ActualGeometryAffineTargets
open Polynomial RR1296D4B2ActualGeometryAffineRescale RR1296D4B2ActualNineGeometryProjection
set_option maxHeartbeats 1000000
lemma affine_D_target {K:Type*}[Field K](h6:(6:K)≠0)(Dbar D:K[X])(hDb:Dbar.Monic)(h9:Dbar.natDegree=9)(hD:D.Monic)(hD9:D.natDegree=9)
 (x t:Fin 9→K)(ht:Function.Injective t)(hx:∀j,x j=2+36*t j)(hDr:∀j,Dbar.eval (x j)=0)(hdt:∀j,D.eval (t j)=0):
 D=C ((6:K)⁻¹)^18*GammaActualLowerTerminal.change36 1 Dbar:=by
 obtain ⟨hmon,hdeg⟩:=change36_monic h6 Dbar hDb h9
 apply monic_nine_match _ D hmon hD hdeg hD9.le t ht _ hdt
 intro j
 rw [eval_mul,eval_pow,eval_C,change36_eval,←hx,hDr, mul_zero]
lemma affine_Y_target {K:Type*}[Field K](h6:(6:K)≠0)(Zbar Y:K[X])(hz:Zbar.natDegree<9)(hy:Y.natDegree<9)
 (x t:Fin 9→K)(ht:Function.Injective t)(hx:∀j,x j=2+36*t j)
 (hYr:∀j,Y.eval (t j)=81*((6:K)⁻¹)^5*Zbar.eval (x j)):
 Y=81*C ((6:K)⁻¹)^5*GammaActualLowerTerminal.change36 1 Zbar:=by
 have h36:(36:K)≠0:=by rw [show (36:K)=6^2 by ring];exact pow_ne_zero 2 h6
 have hY: (81*C ((6:K)⁻¹)^5*GammaActualLowerTerminal.change36 1 Zbar).natDegree<9:=by
  have hcoeff:((81:K[X])*C ((6:K)⁻¹)^5)=C (81*((6:K)⁻¹)^5):=by rw [map_mul,map_pow,map_ofNat]
  rw [hcoeff]
  by_cases H:81*((6:K)⁻¹)^5=0
  · rw [H,map_zero,zero_mul,natDegree_zero];decide
  · rw [natDegree_C_mul H,change36_deg h36];exact hz
 apply small_nine_match Y _ hy hY t ht
 intro j
 rw [eval_mul,eval_mul,eval_ofNat,eval_pow,eval_C,change36_eval,←hx,hYr]
#print axioms affine_D_target
#print axioms affine_Y_target
end RR1296D4B2ActualGeometryAffineTargets
