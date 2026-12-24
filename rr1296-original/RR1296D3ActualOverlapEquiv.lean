import RR1296D3ActualOverlap
set_option maxHeartbeats 1200000
namespace RR1296D3ActualOverlapEquiv
open Polynomial RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine
open RR1296D3TwoChartUniversal RR1296D3ActualOverlap
variable {K : Type*} [Field K] [CharZero K]
theorem forward_const (c : K) :
    (overlapForward (K:=K)) (algebraMap K (FiniteOverlap K) c)=algebraMap K (InfinityOverlap K) c := by
  rw [IsScalarTower.algebraMap_apply K (ActualAffine K) (FiniteOverlap K)]
  unfold overlapForward
  rw [IsLocalization.Away.lift_eq]
  exact finiteMap_const _ _ _ _
theorem backward_const (c : K) :
    (overlapBackward (K:=K)) (algebraMap K (InfinityOverlap K) c)=algebraMap K (FiniteOverlap K) c := by
  rw [IsScalarTower.algebraMap_apply K (InfinityAffine K) (InfinityOverlap K)]
  unfold overlapBackward
  rw [IsLocalization.Away.lift_eq]
  exact infinityMap_const _ _ _ _
theorem back_forward_z : overlapBackward (overlapForward (fz (K:=K)))=fz := by
  rw [forward_fz,map_mul,map_pow,backward_iw,backward_is]
  have H : (ft (K:=K))^2*fs^2=1 := by rw [←mul_pow,mul_comm ft fs,fs_ft,one_pow]
  rw [mul_assoc,H,mul_one]
theorem forward_back_w : overlapForward (overlapBackward (iw (K:=K)))=iw := by
  rw [backward_iw,map_mul,map_pow,forward_fz,forward_ft]
  have H : (is (K:=K))^2*it^2=1 := by rw [←mul_pow,mul_comm is it,it_is,one_pow]
  rw [mul_assoc,H,mul_one]
theorem back_forward : (overlapBackward (K:=K)).comp overlapForward=RingHom.id _ := by
  apply IsLocalization.ringHom_ext (M:=Submonoid.powers (finite_s (K:=K)))
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      change overlapBackward (overlapForward (algebraMap K (FiniteOverlap K) c))=algebraMap K (FiniteOverlap K) c
      rw [forward_const,backward_const]
    · change overlapBackward (overlapForward (fs (K:=K)))=fs
      rw [forward_fs,backward_is]
  · change overlapBackward (overlapForward (fz (K:=K)))=fz
    exact back_forward_z
theorem forward_back : (overlapForward (K:=K)).comp overlapBackward=RingHom.id _ := by
  apply IsLocalization.ringHom_ext (M:=Submonoid.powers (infinity_t (K:=K)))
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      change overlapForward (overlapBackward (algebraMap K (InfinityOverlap K) c))=algebraMap K (InfinityOverlap K) c
      rw [backward_const,forward_const]
    · change overlapForward (overlapBackward (it (K:=K)))=it
      rw [backward_it,forward_ft]
  · change overlapForward (overlapBackward (iw (K:=K)))=iw
    exact forward_back_w
noncomputable def actualOverlapRingEquiv : FiniteOverlap K ≃+* InfinityOverlap K :=
  RingEquiv.ofRingHom overlapForward overlapBackward forward_back back_forward
#print axioms back_forward
#print axioms forward_back
#print axioms actualOverlapRingEquiv
end RR1296D3ActualOverlapEquiv

