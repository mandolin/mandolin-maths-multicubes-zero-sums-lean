import RR1296D3ActualOverlapRegular
namespace RR1296D3ActualOverlapPoleIff
open Polynomial RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3InfinityAffineMap
open RR1296D3TwoChartUniversal RR1296D3ActualOverlap RR1296D3ActualOverlapEquiv RR1296D3ActualOverlapRegular
open RR1296D3ActualAffinePoleSpace RR1296D3ActualTwoChartRegular RR1296D3InfinityLaurentExact
open HahnSeries
open scoped BigOperators LaurentSeries
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def BtoLaurent (W : PowerSeries K) (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    InfinityAffine K →+* LaurentSeries K := (ofPowerSeries ℤ K).comp (infinityAffineToSeries W hc)
theorem BtoLaurent_t (W : PowerSeries K) (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    BtoLaurent W hc infinity_t=single (1:ℤ) 1 := by
  unfold BtoLaurent infinity_t
  rw [RingHom.comp_apply,infinity_base_image]
  change (ofPowerSeries ℤ K) (Polynomial.X.eval₂ PowerSeries.C PowerSeries.X)=_
  rw [eval₂_X,ofPowerSeries_X]
theorem BtoLaurent_w (W : PowerSeries K) (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    BtoLaurent W hc infinity_w=ofPowerSeries ℤ K W := by
  unfold BtoLaurent infinity_w
  rw [RingHom.comp_apply,infinity_root_image]
theorem BtoLaurent_const (W : PowerSeries K) (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) (c : K) :
    BtoLaurent W hc (algebraMap K (InfinityAffine K) c)=HahnSeries.C c := by
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) (InfinityAffine K)]
  unfold BtoLaurent
  rw [RingHom.comp_apply,infinity_base_image]
  change (ofPowerSeries ℤ K) ((Polynomial.C c).eval₂ PowerSeries.C PowerSeries.X)=_
  rw [eval₂_C,ofPowerSeries_C]
theorem BtoLaurent_unit (W : PowerSeries K) (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    IsUnit (BtoLaurent W hc infinity_t) := by
  rw [BtoLaurent_t]
  apply IsUnit.of_mul_eq_one (single (-1:ℤ) 1)
  rw [single_mul_single]
  simp
noncomputable def overlapToLaurent (W : PowerSeries K) (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    InfinityOverlap K →+* LaurentSeries K := IsLocalization.Away.lift infinity_t (BtoLaurent_unit W hc)
theorem overlapToLaurent_t (W : PowerSeries K) (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    overlapToLaurent W hc it=single (1:ℤ) 1 := by
  unfold overlapToLaurent it
  rw [IsLocalization.Away.lift_eq,BtoLaurent_t]
theorem overlapToLaurent_w (W : PowerSeries K) (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    overlapToLaurent W hc iw=ofPowerSeries ℤ K W := by
  unfold overlapToLaurent iw
  rw [IsLocalization.Away.lift_eq,BtoLaurent_w]
theorem overlapToLaurent_is (W : PowerSeries K) (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    overlapToLaurent W hc is=single (-1:ℤ) 1 := by
  have H := congrArg (overlapToLaurent W hc) (it_is (K:=K))
  rw [map_mul,map_one,overlapToLaurent_t] at H
  calc
    _=1*overlapToLaurent W hc is := by simp
    _=(single (-1:ℤ) (1:K)*single (1:ℤ) 1)*overlapToLaurent W hc is := by rw [single_mul_single]; simp
    _=single (-1:ℤ) 1*(single (1:ℤ) 1*overlapToLaurent W hc is) := by ring
    _=_ := by rw [H,mul_one]
theorem overlapToLaurent_const (W : PowerSeries K) (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) (c : K) :
    overlapToLaurent W hc (algebraMap K (InfinityOverlap K) c)=HahnSeries.C c := by
  rw [IsScalarTower.algebraMap_apply K (InfinityAffine K) (InfinityOverlap K)]
  unfold overlapToLaurent
  rw [IsLocalization.Away.lift_eq,BtoLaurent_const]
theorem A_overlap_laurent_map (W : PowerSeries K) (hc : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    ((overlapToLaurent W hc).comp overlapForward).comp (algebraMap (ActualAffine K) (FiniteOverlap K)) =
      actualAffineToLaurent W hc := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      change overlapToLaurent W hc (overlapForward (algebraMap K (FiniteOverlap K) c))=
        actualAffineToLaurent W hc (algebraMap (Polynomial K) (ActualAffine K) (C c))
      rw [forward_const,overlapToLaurent_const,base_image]
      change _ = (C c).eval₂ HahnSeries.C affineS
      rw [eval₂_C]
    · change overlapToLaurent W hc (overlapForward (fs (K:=K)))=
        actualAffineToLaurent W hc (algebraMap (Polynomial K) (ActualAffine K) X)
      rw [forward_fs,overlapToLaurent_is,base_image]
      change _ = Polynomial.X.eval₂ HahnSeries.C affineS
      rw [eval₂_X]
      rfl
  · change overlapToLaurent W hc (overlapForward (fz (K:=K)))=
      actualAffineToLaurent W hc (AdjoinRoot.root (actualCurvePoly (K:=K)))
    rw [forward_fz,map_mul,map_pow,overlapToLaurent_w,overlapToLaurent_is,root_image]
    unfold affineZ
    rw [single_pow]
    simp [mul_comm]
theorem poleBound_iff_actual_overlap (n : Nat) (hn : 4 ≤ n) (p : ActualAffine K) :
    poleBound n p ↔ ∃ q : InfinityAffine K, it^n*overlapForward (algebraMap (ActualAffine K) (FiniteOverlap K) p)=
      algebraMap (InfinityAffine K) (InfinityOverlap K) q := by
  constructor
  · exact regular_overlap_exists n hn p
  · rintro ⟨q,hq⟩
    apply (poleBound_iff_regular_infinity n hn p).mpr
    refine ⟨q,?_⟩
    intro a ha W hw hc
    have H := congrArg (overlapToLaurent W hc) hq
    simp only [map_mul,map_pow,overlapToLaurent_t] at H
    have E := RingHom.congr_fun (A_overlap_laurent_map W hc) p
    simp only [RingHom.comp_apply] at E
    rw [E] at H
    unfold overlapToLaurent at H
    rw [IsLocalization.Away.lift_eq] at H
    rw [←RatFunc.single_one_eq_pow] at H
    exact H
#print axioms A_overlap_laurent_map
#print axioms poleBound_iff_actual_overlap
end RR1296D3ActualOverlapPoleIff
