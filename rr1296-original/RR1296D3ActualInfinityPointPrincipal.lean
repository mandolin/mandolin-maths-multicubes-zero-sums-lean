import RR1296D3LocalPointCofactor
import RR1296D3ActualInfinityAffine
namespace RR1296D3ActualInfinityPointPrincipal
open Polynomial RR1296D3ActualInfinityAffine RR1296D3AffinePointIdeal RR1296D3AffinePointLocalRing RR1296D3LocalPointCofactor
variable {K : Type*} [Field K] [CharZero K]
local notation "P" => infinityCurvePoly (K:=K)
theorem infinity_point_valid (c : K) (h : 4*c^3=1) : (P).eval₂ (evalRingHom 0) c=0 := by
  rw [infinityCurvePoly,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
  change c^3-(infinityBottom (K:=K)).eval 0=0
  rw [infinityBottom,eval_mul,eval_C,eval_sub,eval_pow,eval_X,eval_one]
  norm_num
  linear_combination h / 4
noncomputable def infinityCof3 (c : K) : InfinityAffine K :=
  pointConst P 4*((pointZ P)^2+pointZ P*pointConst P c+(pointConst P c)^2)
theorem infinity_affine_relation : pointConst P 4*(pointZ P)^3=1-(pointS P)^6 := by
  have H := AdjoinRoot.mk_self (f:=P)
  change AdjoinRoot.mk P (X^3-C (infinityBottom (K:=K)))=0 at H
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at H
  have H0 := sub_eq_zero.mp H
  rw [infinityBottom,map_mul,map_sub,map_pow,map_one] at H0
  change (pointZ P)^3=pointConst P (1/4:K)*(1-(pointS P)^6) at H0
  rw [H0,←mul_assoc,←map_mul]
  norm_num
theorem infinity_cofactor_identity (c : K) (h : 4*c^3=1) :
    (pointZ P-pointConst P c)*infinityCof3 c=(pointS P-pointConst P 0)*(-(pointS P)^5) := by
  have hp := congrArg (pointConst P) h
  simp only [map_mul,map_pow,map_one] at hp
  change pointConst P 4*(pointConst P c)^3=1 at hp
  unfold infinityCof3
  rw [map_zero,sub_zero]
  linear_combination infinity_affine_relation (K:=K) - hp
theorem infinity_point_principal (c : K) (h : 4*c^3=1) :
    IsLocalRing.maximalIdeal (PointLocal P 0 c (infinity_point_valid c h)) =
    Ideal.span {pointLocalMap P 0 c (infinity_point_valid c h) (pointS P-pointConst P 0)} := by
  apply principal_from_cofactor_s P 0 c _ (infinityCof3 c) (-(pointS P)^5) (infinity_cofactor_identity c h)
  have hc : c≠0 := by intro E; rw [E] at h; norm_num at h
  unfold infinityCof3
  simp only [map_mul,map_add,map_pow,eval_const,eval_z]
  have h3 : c^2+c*c+c^2=3*c^2 := by ring
  rw [h3]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero _ hc))
#print axioms infinity_point_principal
end RR1296D3ActualInfinityPointPrincipal
