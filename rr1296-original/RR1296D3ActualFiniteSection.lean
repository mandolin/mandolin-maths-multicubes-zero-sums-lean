import RR1296D3ActualColumnSection
import RR1296D3ActiveFormalOrder
namespace RR1296D3ActualFiniteSection
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace
open RR1296D3ActualColumnSection RR1296D3QuarticJets RR1296D3Bridge
open RR1296D3ActiveFormalOrder RR1296D3ActiveFiberRemainder RR1296D3ActiveCurvePoints
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
noncomputable def finiteBaseEval (a : K) : Polynomial K →+* PowerSeries K :=
  Polynomial.eval₂RingHom PowerSeries.C (localS a)
theorem finite_eval_zero (a : K) (Z : PowerSeries K)
    (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1) :
    (actualCurvePoly (K:=K)).eval₂ (finiteBaseEval a) Z=0 := by
  unfold actualCurvePoly
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
  apply sub_eq_zero.mpr
  change Z^3=(rrBottom (K:=K)).eval₂ PowerSeries.C (localS a)
  rw [rrBottom,eval₂_mul,eval₂_C,eval₂_sub,eval₂_pow,eval₂_X,eval₂_one,←hZ,←mul_assoc,←map_mul]
  norm_num
noncomputable def actualAffineToFinite (a : K) (Z : PowerSeries K)
    (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1) : ActualAffine K →+* PowerSeries K :=
  AdjoinRoot.lift (finiteBaseEval a) Z (finite_eval_zero a Z hZ)
theorem finite_root_image (a : K) (Z : PowerSeries K)
    (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1) :
    actualAffineToFinite a Z hZ (AdjoinRoot.root (actualCurvePoly (K:=K)))=Z :=
  AdjoinRoot.lift_root _
theorem finite_base_image (a : K) (Z : PowerSeries K)
    (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1) (p : Polynomial K) :
    actualAffineToFinite a Z hZ (algebraMap (Polynomial K) (ActualAffine K) p)=finiteBaseEval a p := by
  rw [AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.lift_of _
variable [IsAlgClosed K]
theorem actual_column_finite_eval (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (a : K) (Z : PowerSeries K) (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1) :
    actualAffineToFinite a Z hZ (actualColumnPoleSpaceEquiv b v).val =
      fullFormalSection b v a Z := by
  rw [actualColumnPoleSpace_monomial,map_sum]
  simp only [map_mul,map_pow,finite_root_image,finite_base_image]
  unfold fullFormalSection
  apply Finset.sum_congr rfl
  intro j _
  change _ = _
  simp [finiteBaseEval,mul_assoc]
theorem actual_active_column_order_one (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (g : Fin 4) (a : K) (Z : PowerSeries K)
    (hz : PowerSeries.constantCoeff Z=(rrVariableZ x y g).eval a)
    (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1) :
    (PowerSeries.X : PowerSeries K) ∣ actualAffineToFinite a Z hZ (actualColumnPoleSpaceEquiv b v).val ↔
      (activeSection x y b v g).eval a=0 := by
  rw [actual_column_finite_eval]
  exact active_order_one_iff_eval x y b v g a Z hz
#print axioms finite_eval_zero
#print axioms actual_column_finite_eval
#print axioms actual_active_column_order_one
end RR1296D3ActualFiniteSection
