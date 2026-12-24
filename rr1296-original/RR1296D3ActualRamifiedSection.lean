import RR1296D3ActualFiniteSection
import RR1296D3G6
namespace RR1296D3ActualRamifiedSection
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace
open RR1296D3ActualColumnSection RR1296D3QuarticJets RR1296D3Bridge RR1296D3LocalCurve
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
noncomputable def ramifiedBaseEval (S : PowerSeries K) : Polynomial K →+* PowerSeries K :=
  Polynomial.eval₂RingHom PowerSeries.C S
theorem ramified_eval_zero (S : PowerSeries K)
    (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    (actualCurvePoly (K:=K)).eval₂ (ramifiedBaseEval S) PowerSeries.X=0 := by
  unfold actualCurvePoly
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
  apply sub_eq_zero.mpr
  change PowerSeries.X^3=(rrBottom (K:=K)).eval₂ PowerSeries.C S
  rw [rrBottom,eval₂_mul,eval₂_C,eval₂_sub,eval₂_pow,eval₂_X,eval₂_one,hS,←mul_assoc,←map_mul]
  norm_num
noncomputable def actualAffineToRamified (S : PowerSeries K)
    (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    ActualAffine K →+* PowerSeries K :=
  AdjoinRoot.lift (ramifiedBaseEval S) PowerSeries.X (ramified_eval_zero S hS)
theorem ramified_root_image (S : PowerSeries K)
    (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    actualAffineToRamified S hS (AdjoinRoot.root (actualCurvePoly (K:=K)))=PowerSeries.X :=
  AdjoinRoot.lift_root _
theorem ramified_base_image (S : PowerSeries K)
    (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) (p : Polynomial K) :
    actualAffineToRamified S hS (algebraMap (Polynomial K) (ActualAffine K) p)=ramifiedBaseEval S p := by
  rw [AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.lift_of _
variable [IsAlgClosed K]
theorem actual_column_ramified_eval (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (S : PowerSeries K) (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    actualAffineToRamified S hS (actualColumnPoleSpaceEquiv b v).val =
      formalChartSection b v S := by
  rw [actualColumnPoleSpace_monomial,map_sum]
  simp only [map_mul,map_pow,ramified_root_image,ramified_base_image]
  unfold formalChartSection
  apply Finset.sum_congr rfl
  intro j _
  simp [ramifiedBaseEval,mul_assoc]
#print axioms actual_column_ramified_eval
end RR1296D3ActualRamifiedSection
