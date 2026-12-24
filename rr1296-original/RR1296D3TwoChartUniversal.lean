import RR1296D3ActualInfinityAffine
import Mathlib.RingTheory.Localization.Away.Basic
namespace RR1296D3TwoChartUniversal
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine
variable {K : Type*} [Field K] [CharZero K]
variable {R : Type*} [CommRing R] [Algebra K R]
noncomputable def finite_s : ActualAffine K := algebraMap (Polynomial K) (ActualAffine K) Polynomial.X
noncomputable def finite_z : ActualAffine K := AdjoinRoot.root (actualCurvePoly (K:=K))
noncomputable def infinity_t : InfinityAffine K := algebraMap (Polynomial K) (InfinityAffine K) Polynomial.X
noncomputable def infinity_w : InfinityAffine K := AdjoinRoot.root (infinityCurvePoly (K:=K))
theorem finite_ring_equation :
    algebraMap K (ActualAffine K) 4 * (finite_z (K:=K))^3 = (finite_s (K:=K))^6-1 := by
  have H := actual_affine_root_relation (K:=K)
  change (finite_z (K:=K))^3 = algebraMap (Polynomial K) (ActualAffine K) (rrBottom (K:=K)) at H
  rw [H,rrBottom,map_mul,map_sub,map_pow,map_one,←mul_assoc]
  have E : algebraMap (Polynomial K) (ActualAffine K) (C (1/4:K)) = algebraMap K (ActualAffine K) (1/4:K) := (IsScalarTower.algebraMap_apply K (Polynomial K) (ActualAffine K) (1/4)).symm
  rw [E]
  rw [←map_mul]
  norm_num [finite_s]
theorem infinity_ring_equation :
    algebraMap K (InfinityAffine K) 4 * (infinity_w (K:=K))^3 = 1-(infinity_t (K:=K))^6 := by
  have H := AdjoinRoot.mk_self (f:=infinityCurvePoly (K:=K))
  change AdjoinRoot.mk (infinityCurvePoly (K:=K)) (Polynomial.X^3-Polynomial.C (infinityBottom (K:=K)))=0 at H
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at H
  have H' : (infinity_w (K:=K))^3=algebraMap (Polynomial K) (InfinityAffine K) (infinityBottom (K:=K)) := sub_eq_zero.mp H
  rw [H',infinityBottom,map_mul,map_sub,map_pow,map_one,←mul_assoc]
  have E : algebraMap (Polynomial K) (InfinityAffine K) (C (1/4:K)) = algebraMap K (InfinityAffine K) (1/4:K) := (IsScalarTower.algebraMap_apply K (Polynomial K) (InfinityAffine K) (1/4)).symm
  rw [E]
  rw [←map_mul]
  norm_num [infinity_t]
theorem finite_eval_generic (s z : R) (h : algebraMap K R 4*z^3=s^6-1) :
    (actualCurvePoly (K:=K)).eval₂ (Polynomial.eval₂RingHom (algebraMap K R) s) z=0 := by
  unfold actualCurvePoly
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
  apply sub_eq_zero.mpr
  change z^3=(rrBottom (K:=K)).eval₂ (algebraMap K R) s
  rw [rrBottom,eval₂_mul,eval₂_C,eval₂_sub,eval₂_pow,eval₂_X,eval₂_one,←h,←mul_assoc,←map_mul]
  norm_num
theorem infinity_eval_generic (t w : R) (h : algebraMap K R 4*w^3=1-t^6) :
    (infinityCurvePoly (K:=K)).eval₂ (Polynomial.eval₂RingHom (algebraMap K R) t) w=0 := by
  unfold infinityCurvePoly
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
  apply sub_eq_zero.mpr
  change w^3=(infinityBottom (K:=K)).eval₂ (algebraMap K R) t
  rw [infinityBottom,eval₂_mul,eval₂_C,eval₂_sub,eval₂_pow,eval₂_X,eval₂_one,←h,←mul_assoc,←map_mul]
  norm_num
noncomputable def finiteMap (s z : R) (h : algebraMap K R 4*z^3=s^6-1) :
    ActualAffine K →+* R :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap K R) s) z (finite_eval_generic s z h)
noncomputable def infinityMap (t w : R) (h : algebraMap K R 4*w^3=1-t^6) :
    InfinityAffine K →+* R :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap K R) t) w (infinity_eval_generic t w h)
theorem finiteMap_s (s z : R) (h : algebraMap K R 4*z^3=s^6-1) :
    finiteMap s z h (finite_s (K:=K))=s := by
  unfold finite_s finiteMap
  rw [AdjoinRoot.algebraMap_eq,AdjoinRoot.lift_of]
  exact eval₂_X (algebraMap K R) s
theorem finiteMap_z (s z : R) (h : algebraMap K R 4*z^3=s^6-1) :
    finiteMap s z h (finite_z (K:=K))=z := AdjoinRoot.lift_root _
theorem infinityMap_t (t w : R) (h : algebraMap K R 4*w^3=1-t^6) :
    infinityMap t w h (infinity_t (K:=K))=t := by
  unfold infinity_t infinityMap
  rw [AdjoinRoot.algebraMap_eq,AdjoinRoot.lift_of]
  exact eval₂_X (algebraMap K R) t
theorem infinityMap_w (t w : R) (h : algebraMap K R 4*w^3=1-t^6) :
    infinityMap t w h (infinity_w (K:=K))=w := AdjoinRoot.lift_root _
theorem finiteMap_const (s z : R) (h : algebraMap K R 4*z^3=s^6-1) (c : K) :
    finiteMap s z h (algebraMap K (ActualAffine K) c)=algebraMap K R c := by
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) (ActualAffine K),AdjoinRoot.algebraMap_eq]
  unfold finiteMap
  rw [AdjoinRoot.lift_of]
  exact eval₂_C (algebraMap K R) s
theorem infinityMap_const (t w : R) (h : algebraMap K R 4*w^3=1-t^6) (c : K) :
    infinityMap t w h (algebraMap K (InfinityAffine K) c)=algebraMap K R c := by
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) (InfinityAffine K),AdjoinRoot.algebraMap_eq]
  unfold infinityMap
  rw [AdjoinRoot.lift_of]
  exact eval₂_C (algebraMap K R) t
#print axioms finite_ring_equation
#print axioms infinity_ring_equation
#print axioms finiteMap_const
#print axioms infinityMap_const
end RR1296D3TwoChartUniversal


