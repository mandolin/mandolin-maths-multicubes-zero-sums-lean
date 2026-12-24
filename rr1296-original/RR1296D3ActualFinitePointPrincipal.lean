import RR1296D3LocalPointCofactor
import RR1296D3ActualAffineNormalForm
namespace RR1296D3ActualFinitePointPrincipal
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D3AffinePointIdeal RR1296D3AffinePointLocalRing RR1296D3LocalPointCofactor
variable {K : Type*} [Field K] [CharZero K]
local notation "P" => actualCurvePoly (K:=K)
theorem finite_point_valid (a c : K) (h : 4*c^3=a^6-1) : (P).eval₂ (evalRingHom a) c = 0 := by
  rw [actualCurvePoly,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
  change c^3 - (rrBottom (K:=K)).eval a = 0
  rw [rrBottom,eval_mul,eval_C,eval_sub,eval_pow,eval_X,eval_one]
  linear_combination h / 4
noncomputable def cof3 (c : K) : ActualAffine K :=
  pointConst P 4*((pointZ P)^2+pointZ P*pointConst P c+(pointConst P c)^2)
noncomputable def cof6 (a : K) : ActualAffine K :=
  (pointS P)^5+(pointS P)^4*pointConst P a+(pointS P)^3*(pointConst P a)^2+
  (pointS P)^2*(pointConst P a)^3+pointS P*(pointConst P a)^4+(pointConst P a)^5
theorem finite_affine_relation : pointConst P 4*(pointZ P)^3=(pointS P)^6-1 := by
  have H := actual_affine_root_relation (K:=K)
  rw [AdjoinRoot.algebraMap_eq,rrBottom,map_mul,map_sub,map_pow,map_one] at H
  change (pointZ P)^3=pointConst P (1/4:K)*((pointS P)^6-1) at H
  rw [H,←mul_assoc,←map_mul]
  norm_num
theorem finite_cofactor_identity (a c : K) (h : 4*c^3=a^6-1) :
    (pointZ P-pointConst P c)*cof3 c=(pointS P-pointConst P a)*cof6 a := by
  have hp := congrArg (pointConst P) h
  simp only [map_mul,map_pow,map_sub,map_one] at hp
  change pointConst P 4*(pointConst P c)^3=(pointConst P a)^6-1 at hp
  unfold cof3 cof6
  linear_combination finite_affine_relation (K:=K) - hp
theorem finite_nonramified_principal (a c : K) (h : 4*c^3=a^6-1) (hc : c≠0) :
    IsLocalRing.maximalIdeal (PointLocal P a c (finite_point_valid a c h)) =
    Ideal.span {pointLocalMap P a c (finite_point_valid a c h) (pointS P-pointConst P a)} := by
  apply principal_from_cofactor_s P a c _ (cof3 c) (cof6 a) (finite_cofactor_identity a c h)
  unfold cof3
  simp only [map_mul,map_add,map_pow,eval_const,eval_z]
  have h3 : c^2+c*c+c^2=3*c^2 := by ring
  rw [h3]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero _ hc))
theorem finite_ramified_principal (a : K) (h : 4*(0:K)^3=a^6-1) :
    IsLocalRing.maximalIdeal (PointLocal P a 0 (finite_point_valid a 0 h)) =
    Ideal.span {pointLocalMap P a 0 (finite_point_valid a 0 h) (pointZ P-pointConst P 0)} := by
  apply principal_from_cofactor_z P a 0 _ (cof3 (0:K)) (cof6 a) (finite_cofactor_identity a 0 h)
  have ha : a≠0 := by intro E; rw [E] at h; norm_num at h
  unfold cof6
  simp only [map_mul,map_add,map_pow,eval_const,eval_s]
  have H : a^5+a^4*a+a^3*a^2+a^2*a^3+a*a^4+a^5=6*a^5 := by ring
  rw [H]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha)
#print axioms finite_nonramified_principal
#print axioms finite_ramified_principal
end RR1296D3ActualFinitePointPrincipal
