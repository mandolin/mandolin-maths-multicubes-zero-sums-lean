import RR1296D3InfinityPoleIff
namespace RR1296D3InfinityAffineMap
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D3InfinityLaurentExact
open HahnSeries
open scoped BigOperators LaurentSeries
variable {K : Type*} [Field K] [CharZero K]
theorem actual_affine_relation_laurent (W : PowerSeries K)
    (hW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    (4:LaurentSeries K)*(affineZ W)^3=(affineS (K:=K))^6-1 := by
  have h := congrArg (ofPowerSeries ℤ K) hW
  simp only [map_mul,map_pow,map_sub,map_one,ofPowerSeries_C,ofPowerSeries_X] at h
  have H : HahnSeries.C (4:K)=(4:LaurentSeries K) := map_ofNat (HahnSeries.C : K →+* LaurentSeries K) 4
  rw [H] at h
  unfold affineZ affineS
  rw [mul_pow,single_pow,single_pow]
  simp only [one_pow]
  calc
    (4:LaurentSeries K)*(single (3 • (-2:ℤ)) 1 * (ofPowerSeries ℤ K W)^3)
        = single (-6:ℤ) 1 * ((4:LaurentSeries K)*(ofPowerSeries ℤ K W)^3) := by norm_num; ring
    _ = single (6 • (-1:ℤ)) 1 - 1 := by
      rw [h,mul_sub,mul_one,single_pow,single_mul_single]
      norm_num
noncomputable def baseEval : Polynomial K →+* LaurentSeries K :=
  Polynomial.eval₂RingHom (HahnSeries.C : K →+* LaurentSeries K) (affineS (K:=K))
theorem actual_curve_eval_zero (W : PowerSeries K)
    (hW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    (actualCurvePoly (K:=K)).eval₂ baseEval (affineZ W)=0 := by
  unfold actualCurvePoly
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
  apply sub_eq_zero.mpr
  have h := actual_affine_relation_laurent W hW
  change affineZ W ^ 3 = (rrBottom (K:=K)).eval₂ (HahnSeries.C : K →+* LaurentSeries K) (affineS (K:=K))
  rw [rrBottom,eval₂_mul,eval₂_C,eval₂_sub,eval₂_pow,eval₂_X,eval₂_one,map_div₀,map_one,map_ofNat]
  rw [← h,← mul_assoc]
  have H : (1 / 4 : LaurentSeries K)*4=1 := by
    apply div_mul_cancel₀
    have h4 : (4:K)≠0 := by norm_num
    have H4 := (HahnSeries.C_injective (Γ:=ℤ) (R:=K)).ne h4
    simpa only [map_ofNat,map_zero] using H4
  rw [H,one_mul]
noncomputable def actualAffineToLaurent (W : PowerSeries K)
    (hW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    ActualAffine K →+* LaurentSeries K :=
  AdjoinRoot.lift baseEval (affineZ W) (actual_curve_eval_zero W hW)
theorem root_image (W : PowerSeries K)
    (hW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    actualAffineToLaurent W hW (AdjoinRoot.root (actualCurvePoly (K:=K)))=affineZ W :=
  AdjoinRoot.lift_root _
theorem base_image (W : PowerSeries K)
    (hW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) (p : Polynomial K) :
    actualAffineToLaurent W hW (algebraMap (Polynomial K) (ActualAffine K) p)=baseEval p := by
  rw [AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.lift_of _
theorem normal_form_image (W : PowerSeries K)
    (hW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) (p : Fin 3 → Polynomial K) :
    actualAffineToLaurent W hW ((normalEquiv (K:=K)).symm p)=
      ∑ j : Fin 3, baseEval (p j) * (affineZ W)^j.val := by
  rw [normalEquiv_symm,map_sum]
  simp only [map_mul,map_pow,root_image,base_image]
#print axioms actual_affine_relation_laurent
#print axioms actual_curve_eval_zero
#print axioms normal_form_image
end RR1296D3InfinityAffineMap




