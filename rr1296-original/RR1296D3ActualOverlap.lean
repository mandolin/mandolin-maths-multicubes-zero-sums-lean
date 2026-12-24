import RR1296D3TwoChartUniversal
namespace RR1296D3ActualOverlap
open Polynomial RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3TwoChartUniversal
variable {K : Type*} [Field K] [CharZero K]
variable {R : Type*} [CommRing R]
theorem inverse_chart_equation (c s z t : R) (h : c*z^3=s^6-1) (hst : s*t=1) :
    c*(z*t^2)^3=1-t^6 := by
  have H : s^6*t^6=1 := by rw [←mul_pow,hst,one_pow]
  calc
    _ = (c*z^3)*t^6 := by ring
    _ = 1-t^6 := by rw [h,sub_mul,H,one_mul]
theorem inverse_chart_equation' (c t w s : R) (h : c*w^3=1-t^6) (hts : t*s=1) :
    c*(w*s^2)^3=s^6-1 := by
  have H : t^6*s^6=1 := by rw [←mul_pow,hts,one_pow]
  calc
    _ = (c*w^3)*s^6 := by ring
    _ = s^6-1 := by rw [h,sub_mul,H,one_mul]
abbrev FiniteOverlap (K : Type*) [Field K] [CharZero K] :=
  Localization.Away (finite_s (K:=K))
abbrev InfinityOverlap (K : Type*) [Field K] [CharZero K] :=
  Localization.Away (infinity_t (K:=K))
noncomputable def fs : FiniteOverlap K := algebraMap (ActualAffine K) (FiniteOverlap K) finite_s
noncomputable def fz : FiniteOverlap K := algebraMap (ActualAffine K) (FiniteOverlap K) finite_z
noncomputable def ft : FiniteOverlap K := IsLocalization.Away.invSelf (finite_s (K:=K))
noncomputable def it : InfinityOverlap K := algebraMap (InfinityAffine K) (InfinityOverlap K) infinity_t
noncomputable def iw : InfinityOverlap K := algebraMap (InfinityAffine K) (InfinityOverlap K) infinity_w
noncomputable def is : InfinityOverlap K := IsLocalization.Away.invSelf (infinity_t (K:=K))
theorem fs_ft : fs (K:=K)*ft=1 := IsLocalization.Away.mul_invSelf (S:=FiniteOverlap K) (finite_s (K:=K))
theorem it_is : it (K:=K)*is=1 := IsLocalization.Away.mul_invSelf (S:=InfinityOverlap K) (infinity_t (K:=K))
theorem finite_overlap_equation :
    algebraMap K (FiniteOverlap K) 4*(fz (K:=K))^3=(fs (K:=K))^6-1 := by
  have H := congrArg (algebraMap (ActualAffine K) (FiniteOverlap K)) (finite_ring_equation (K:=K))
  simp only [map_mul,map_pow,map_sub,map_one,←IsScalarTower.algebraMap_apply K (ActualAffine K) (FiniteOverlap K)] at H
  exact H
theorem infinity_overlap_equation :
    algebraMap K (InfinityOverlap K) 4*(iw (K:=K))^3=1-(it (K:=K))^6 := by
  have H := congrArg (algebraMap (InfinityAffine K) (InfinityOverlap K)) (infinity_ring_equation (K:=K))
  simp only [map_mul,map_pow,map_sub,map_one,←IsScalarTower.algebraMap_apply K (InfinityAffine K) (InfinityOverlap K)] at H
  exact H
noncomputable def AtoB : ActualAffine K →+* InfinityOverlap K :=
  finiteMap is (iw*is^2) (inverse_chart_equation' _ _ _ _ infinity_overlap_equation it_is)
noncomputable def BtoA : InfinityAffine K →+* FiniteOverlap K :=
  infinityMap ft (fz*ft^2) (inverse_chart_equation _ _ _ _ finite_overlap_equation fs_ft)
theorem AtoB_s : (AtoB (K:=K)) finite_s=is := finiteMap_s _ _ _
theorem AtoB_z : (AtoB (K:=K)) finite_z=iw*is^2 := finiteMap_z _ _ _
theorem BtoA_t : (BtoA (K:=K)) infinity_t=ft := infinityMap_t _ _ _
theorem BtoA_w : (BtoA (K:=K)) infinity_w=fz*ft^2 := infinityMap_w _ _ _
theorem AtoB_unit : IsUnit ((AtoB (K:=K)) finite_s) := by
  rw [AtoB_s]
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm,it_is])
theorem BtoA_unit : IsUnit ((BtoA (K:=K)) infinity_t) := by
  rw [BtoA_t]
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm,fs_ft])
noncomputable def overlapForward : FiniteOverlap K →+* InfinityOverlap K :=
  IsLocalization.Away.lift finite_s AtoB_unit
noncomputable def overlapBackward : InfinityOverlap K →+* FiniteOverlap K :=
  IsLocalization.Away.lift infinity_t BtoA_unit
theorem forward_fs : (overlapForward (K:=K)) fs=is := by
  unfold overlapForward fs
  rw [IsLocalization.Away.lift_eq,AtoB_s]
theorem forward_fz : (overlapForward (K:=K)) fz=iw*is^2 := by
  unfold overlapForward fz
  rw [IsLocalization.Away.lift_eq,AtoB_z]
theorem backward_it : (overlapBackward (K:=K)) it=ft := by
  unfold overlapBackward it
  rw [IsLocalization.Away.lift_eq,BtoA_t]
theorem backward_iw : (overlapBackward (K:=K)) iw=fz*ft^2 := by
  unfold overlapBackward iw
  rw [IsLocalization.Away.lift_eq,BtoA_w]
theorem forward_ft : (overlapForward (K:=K)) ft=it := by
  have H := congrArg overlapForward (fs_ft (K:=K))
  simp only [map_mul,map_one,forward_fs] at H
  calc
    _=1*overlapForward ft := by simp
    _=(it*is)*overlapForward ft := by rw [it_is]
    _=it*(is*overlapForward ft) := by ring
    _=it := by rw [H,mul_one]
theorem backward_is : (overlapBackward (K:=K)) is=fs := by
  have H := congrArg overlapBackward (it_is (K:=K))
  simp only [map_mul,map_one,backward_it] at H
  calc
    _=1*overlapBackward is := by simp
    _=(fs*ft)*overlapBackward is := by rw [fs_ft]
    _=fs*(ft*overlapBackward is) := by ring
    _=fs := by rw [H,mul_one]
#print axioms forward_ft
#print axioms backward_is
end RR1296D3ActualOverlap

