import RR1296D4AActualProductionNormScale
import RR1296D3ActualFiniteLocalOrder
import Mathlib.RingTheory.PowerSeries.Order
namespace RR1296D4ANormLocalOrders
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D4AActualSectionNorm RR1296D3ActualFiniteSection RR1296D3QuarticJets
open PowerSeries
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem cubicNormSplitRing {R : Type*} [CommRing R] (A b c w : R) (hw : w^2+w+1=0) :
    A^3+b^3+c^3-3*A*b*c=(A+b+c)*(A+b*w+c*w^2)*(A+b*w^2+c*w) := by
  have h3 : w^3=1 := by linear_combination (w-1)*hw
  have h4 : w^4=w := by rw [show (4:Nat)=3+1 by decide,pow_add,h3,pow_one,one_mul]
  have hs : w+w^2= -1 := by linear_combination hw
  have hp : (A+b*w+c*w^2)*(A+b*w^2+c*w)=A^2+b^2+c^2-A*b-A*c-b*c := by
    calc
      _ = A^2+A*(b+c)*(w+w^2)+(b^2+c^2)*w^3+b*c*(w^2+w^4) := by ring
      _ = _ := by rw [h3,h4,show w^2+w=w+w^2 by ring,hs]; ring
  symm
  rw [mul_assoc,hp]
  ring
noncomputable def finiteSeriesValue (p : ActualAffine K) (a : K) (Z : PowerSeries K) : PowerSeries K :=
  finiteBaseEval a (normalEquiv p 0)+finiteBaseEval a (normalEquiv p 1)*Z+finiteBaseEval a (normalEquiv p 2)*Z^2
theorem finiteSeriesValue_actual (p : ActualAffine K) (a : K) (Z : PowerSeries K)
    (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1) :
    actualAffineToFinite a Z hZ p=finiteSeriesValue p a Z := by
  have H := normalEquiv_symm (normalEquiv p)
  rw [LinearEquiv.symm_apply_apply] at H
  conv_lhs => rw [H]
  simp only [map_sum,map_mul,map_pow,finite_root_image,finite_base_image,Fin.sum_univ_succ]
  simp [finiteSeriesValue,actualAffineToFinite,AdjoinRoot.lift_of,AdjoinRoot.lift_root]
  ring
theorem finiteNormSeriesFactor (p : ActualAffine K) (a w : K) (Z : PowerSeries K)
    (hw : w^2+w+1=0) (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1) :
    finiteBaseEval a (sectionNorm p)=finiteSeriesValue p a Z *
      finiteSeriesValue p a (PowerSeries.C w*Z) *
      finiteSeriesValue p a ((PowerSeries.C w)^2*Z) := by
  have hw' : (PowerSeries.C w)^2+PowerSeries.C w+1=0 := by
    simpa only [map_add,map_pow,map_one,map_zero] using congrArg (PowerSeries.C : K→+*PowerSeries K) hw
  have h3 : (PowerSeries.C w)^3=1 := by linear_combination (PowerSeries.C w-1)*hw'
  have h4 : (PowerSeries.C w)^4=PowerSeries.C w := by rw [show (4:Nat)=3+1 by decide,pow_add,h3,pow_one,one_mul]
  have hT : Z^3=finiteBaseEval a (rrBottom (K:=K)) := by
    have H := finite_eval_zero a Z hZ
    unfold actualCurvePoly at H
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C] at H
    exact sub_eq_zero.mp H
  unfold sectionNorm finiteSeriesValue
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  rw [←hT]
  have H := cubicNormSplitRing (finiteBaseEval a (normalEquiv p 0))
    (finiteBaseEval a (normalEquiv p 1)*Z) (finiteBaseEval a (normalEquiv p 2)*Z^2) (PowerSeries.C w) hw'
  rw [show ((PowerSeries.C w)^2*Z)^2=(PowerSeries.C w)^4*Z^2 by ring,h4]
  linear_combination H
theorem finiteNormLocalOrder (p : ActualAffine K) (a w : K) (Z : PowerSeries K)
    (hw : w^2+w+1=0) (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1) :
    (finiteBaseEval a (sectionNorm p)).order=(finiteSeriesValue p a Z).order+
      (finiteSeriesValue p a (PowerSeries.C w*Z)).order+
      (finiteSeriesValue p a ((PowerSeries.C w)^2*Z)).order := by
  rw [finiteNormSeriesFactor p a w Z hw hZ,PowerSeries.order_mul,PowerSeries.order_mul]
#print axioms finiteSeriesValue_actual
#print axioms finiteNormSeriesFactor
#print axioms finiteNormLocalOrder
end RR1296D4ANormLocalOrders

