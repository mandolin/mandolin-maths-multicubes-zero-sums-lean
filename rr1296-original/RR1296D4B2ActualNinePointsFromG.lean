import RR1296D4B2ActualNumberFieldGammaNine
namespace RR1296D4B2ActualNinePointsFromG
open Polynomial RR1296D4B2ActualTargetInterpolation RR1296D4B2ActualGeometryAffineRescale
set_option maxHeartbeats 1000000
def rootX {K:Type*}[Field K](t:K):K:=2+36*t
def rootZ {K:Type*}[Field K](g:K[X])(t:K):K:=96*g.eval t
lemma rootX_inj {K:Type*}[Field K](h6:(6:K)≠0):Function.Injective (rootX (K:=K)):=by
 intro x y h
 have h36:(36:K)≠0:=by rw [show (36:K)=6^2 by ring];exact pow_ne_zero 2 h6
 apply mul_left_cancel₀ h36
 exact add_left_cancel h
lemma rootZ_normalized {K:Type*}[Field K](h6:(6:K)≠0)(g:K[X])(t:K):
 81*((6:K)⁻¹)^5*rootZ g t=g.eval t:=by
 unfold rootZ
 field_simp
 ring
lemma rootZ_cube {K:Type*}[Field K](g:K[X])(t:K)(ht:g.eval t^3=(targetP:K[X]).eval t):
 (rootZ g t)^3=GammaActualLowerTerminal.P.eval (rootX t):=by
 have H:=congrArg (fun f:K[X]=>f.eval t) (GammaActualLowerTerminal.change36_P (1:K) (by simp))
 rw [change36_eval,eval_mul,eval_pow,eval_ofNat] at H
 have E:GammaActualLowerTerminal.Pe (1:K)=targetP:=by simp [GammaActualLowerTerminal.Pe,targetP,C_ofNat]
 rw [E] at H
 unfold rootX rootZ
 rw [mul_pow,ht]
 simpa using H.symm
lemma actual_nine_points_from_f (p:ℕ)[Fact p.Prime](h6:(6:ZMod p)≠0)(g f:ℤ[X])(hf:f=g^3-targetP)(t:Fin 9→ZMod p)(ht:Function.Injective t)
 (hroot:∀j,(f.map (Int.castRingHom (ZMod p))).eval (t j)=0):
 let G:=g.map (Int.castRingHom (ZMod p))
 let x:=rootX ∘ t
 let z:=rootZ G ∘ t
 Function.Injective x∧(∀j,x j=2+36*t j)∧(∀j,(z j)^3=GammaActualLowerTerminal.P.eval (x j))∧
 (∀j,G.eval (t j)=81*((6:ZMod p)⁻¹)^5*z j):=by
 refine ⟨(rootX_inj h6).comp ht,fun j=>rfl,?_,?_⟩
 · intro j
   apply rootZ_cube
   have H:=hroot j
   rw [hf,Polynomial.map_sub,Polynomial.map_pow,eval_sub,eval_pow] at H
   have HE:(targetP:ℤ[X]).map (Int.castRingHom (ZMod p))=targetP:=by simp [targetP]
   rw [HE] at H
   exact sub_eq_zero.mp H
 · intro j;exact (rootZ_normalized h6 _ _).symm
#print axioms actual_nine_points_from_f
end RR1296D4B2ActualNinePointsFromG
