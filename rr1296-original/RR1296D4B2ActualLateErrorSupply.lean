import RR1296D4B2ActualGeometryNineToLate
import RR1296D4B2ActualUpperTailRecovery
namespace RR1296D4B2ActualLateErrorSupply
open Polynomial RR1296D4B2ActualTargetInterpolation RR1296D4B2ActualNineRootRemainder RR1296D4B2ActualGeometryAffineRescale RR1296D4B2ActualUpperTailRecovery
set_option maxHeartbeats 1200000
lemma physical_to_target_cube {K:Type*}[Field K](h6:(6:K)≠0)(x z t:K)(hx:x=2+36*t)(hP:z^3=GammaActualLowerTerminal.P.eval x):
 (81*((6:K)⁻¹)^5*z)^3=(targetP:K[X]).eval t:=by
 have H:=congrArg (fun f:K[X]=>f.eval t) (GammaActualLowerTerminal.change36_P (1:K) (by simp))
 rw [change36_eval,←hx,←hP,eval_mul,eval_pow,eval_ofNat] at H
 have E:GammaActualLowerTerminal.Pe (1:K)=targetP:=by simp [GammaActualLowerTerminal.Pe,targetP,C_ofNat]
 rw [E] at H
 have h2:(2:K)≠0:=by intro H;apply h6;linear_combination 3*H
 have h3:(3:K)≠0:=by intro H;apply h6;linear_combination 2*H
 have h96:(96:K)≠0:=by rw [show (96:K)=2^5*3 by ring]; exact mul_ne_zero (pow_ne_zero _ h2) h3
 have hs:81*((6:K)⁻¹)^5=(96:K)⁻¹:=by field_simp;ring
 rw [hs,mul_pow,H,←mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ h96),one_mul]
lemma actual_late_error_supply (p:ℕ)[Fact p.Prime](h6:(6:ZMod p)≠0)(D Y:ℤ[X])(hD:D.Monic)(hD9:D.natDegree=9)
 (x z t:Fin 9→ZMod p)(ht:Function.Injective t)(hxt:∀j,x j=2+36*t j)(hP:∀j,(z j)^3=GammaActualLowerTerminal.P.eval (x j))
 (hDt:∀j,(D.map (Int.castRingHom (ZMod p))).eval (t j)=0)
 (hYt:∀j,(Y.map (Int.castRingHom (ZMod p))).eval (t j)=81*((6:ZMod p)⁻¹)^5*z j):
 ∃e:ℤ[X],e.natDegree<9 ∧ (Y^3-targetP)%ₘ D=C (p:ℤ)*e:=by
 apply q_short_remainder p D _ hD hD9
 apply actual_nine_root_rem_mod p D (Y^3-targetP) hD hD9 t ht hDt
 intro j
 have H:=physical_to_target_cube h6 (x j) (z j) (t j) (hxt j) (hP j)
 have T:(targetP:ℤ[X]).map (Int.castRingHom (ZMod p))=targetP:=by simp [targetP]
 rw [Polynomial.map_sub,Polynomial.map_pow,T,eval_sub,eval_pow,hYt,H,sub_self]
#print axioms actual_late_error_supply
end RR1296D4B2ActualLateErrorSupply
