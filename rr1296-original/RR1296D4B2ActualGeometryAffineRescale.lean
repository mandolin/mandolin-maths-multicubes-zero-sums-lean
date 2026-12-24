import RR1296D4B2ActualNineGeometryProjection
namespace RR1296D4B2ActualGeometryAffineRescale
open Polynomial RR1296D4B2ActualNineGeometryProjection
set_option maxHeartbeats 1000000
lemma change36_eval {K:Type*}[CommRing K](f:K[X])(t:K):(GammaActualLowerTerminal.change36 1 f).eval t=f.eval (2+36*t):=by
 change (f.comp (C (2*(1:K))+36*X)).eval t=_
 rw [eval_comp];simp
lemma linear_deg {K:Type*}[Field K](h36:(36:K)≠0):(C (2*(1:K))+36*X:K[X]).natDegree=1:=by
 have HC:(36:K[X])=C (36:K):=(map_ofNat C 36).symm
 rw [HC,natDegree_add_eq_right_of_natDegree_lt]
 · rw [natDegree_C_mul h36,natDegree_X]
 · rw [natDegree_C,natDegree_C_mul h36,natDegree_X];decide
lemma change36_deg {K:Type*}[Field K](h36:(36:K)≠0)(f:K[X]):
 (GammaActualLowerTerminal.change36 1 f).natDegree=f.natDegree :=by
 change (f.comp (C (2*(1:K))+36*X)).natDegree=_
 rw [natDegree_comp,linear_deg h36,mul_one]
lemma change36_monic {K:Type*}[Field K](h6:(6:K)≠0)(D:K[X])(hm:D.Monic)(h9:D.natDegree=9):
 (C ((6:K)⁻¹)^18*GammaActualLowerTerminal.change36 1 D).Monic ∧
 (C ((6:K)⁻¹)^18*GammaActualLowerTerminal.change36 1 D).natDegree=9:=by
 have h36:(36:K)≠0:=by rw [show (36:K)=6^2 by ring];exact pow_ne_zero 2 h6
 have hhi:(6:K)⁻¹^18≠0:=pow_ne_zero _ (inv_ne_zero h6)
 have hdeg:=linear_deg h36
 have hlc:(C (2*(1:K))+36*X:K[X]).leadingCoeff=36:=by
  rw [leadingCoeff,hdeg]
  simp
 constructor
 · unfold Monic
   change (C ((6:K)⁻¹)^18*D.comp (C (2*(1:K))+36*X)).leadingCoeff=1
   rw [←map_pow,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp (by omega),hm,h9,hlc,one_mul]
   exact RR1296D4B2ActualRescaledResidue.scale_identity _ (mul_inv_cancel₀ h6)
 · rw [←map_pow,natDegree_C_mul hhi,change36_deg h36,h9]
lemma small_nine_match {K:Type*}[Field K](P Q:K[X])(hP:P.natDegree<9)(hQ:Q.natDegree<9)(x:Fin 9→K)(hx:Function.Injective x)
 (h:∀i,P.eval (x i)=Q.eval (x i)):P=Q:=by
 apply sub_eq_zero.mp
 apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
 · intro i;rw [eval_sub,h,sub_self]
 · rw [Fintype.card_fin];exact (natDegree_sub_le P Q).trans_lt (max_lt hP hQ)
#print axioms change36_eval
#print axioms change36_monic
#print axioms small_nine_match
end RR1296D4B2ActualGeometryAffineRescale
