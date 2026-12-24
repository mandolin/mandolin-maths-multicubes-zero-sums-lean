import RR1296D4ABaseMultiplicity
namespace RR1296D4ARamifiedNormOrder
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D4AActualSectionNorm RR1296D3ActualFiniteSection RR1296D3ActualRamifiedSection RR1296D4ANormLocalOrders RR1296D4ABaseMultiplicity
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem rescale_C (w a : K) : PowerSeries.rescale w (PowerSeries.C a)=PowerSeries.C a := by
  ext n
  by_cases h : n=0 <;> simp [PowerSeries.coeff_rescale,PowerSeries.coeff_C,h]
theorem rescale_order (f : PowerSeries K) (w : K) (hw : w≠0) :
    (PowerSeries.rescale w f).order=f.order := by
  obtain ⟨h1,h2⟩ := PowerSeries.order_eq.mp (rfl : f.order=f.order)
  apply PowerSeries.order_eq.mpr
  constructor
  · intro i hi
    rw [PowerSeries.coeff_rescale]
    exact mul_ne_zero (pow_ne_zero _ hw) (h1 i hi)
  · intro i hi
    rw [PowerSeries.coeff_rescale,h2 i hi,mul_zero]
theorem ramified_rescale_base (a w : K) (ha : a≠0) (hw : w^3=1)
    (S : PowerSeries K) (hS0 : PowerSeries.constantCoeff S=a)
    (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    PowerSeries.rescale w S=S := by
  let R := PowerSeries.rescale w S
  have hR0 : PowerSeries.constantCoeff R=a := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff,show R=PowerSeries.rescale w S by rfl,PowerSeries.coeff_rescale,pow_zero,one_mul,PowerSeries.coeff_zero_eq_constantCoeff,hS0]
  have hR : R^6=S^6 := by
    have H := congrArg (PowerSeries.rescale w) hS
    simp only [map_sub,map_pow,map_one,map_mul,rescale_C,PowerSeries.rescale_X] at H
    have Hc : (PowerSeries.C w)^3=1 := by rw [←map_pow,hw,map_one]
    rw [mul_pow,Hc,one_mul] at H
    change R^6-1=PowerSeries.C (4:K)*PowerSeries.X^3 at H
    linear_combination H-hS
  let Q := R^5+R^4*S+R^3*S^2+R^2*S^3+R*S^4+S^5
  have hQ : (R-S)*Q=0 := by unfold Q; linear_combination hR
  have hQc : PowerSeries.constantCoeff Q=6*a^5 := by
    unfold Q
    simp only [map_add,map_mul,map_pow,hR0,hS0]
    ring
  have hQ0 : Q≠0 := by
    intro e
    rw [e,map_zero] at hQc
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha) hQc.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hQ).resolve_right hQ0)
theorem rescale_seriesBase (S : PowerSeries K) (w : K) (hS : PowerSeries.rescale w S=S) (p : K[X]) :
    PowerSeries.rescale w (seriesBase S p)=seriesBase S p := by
  have H : (PowerSeries.rescale w).comp (seriesBase S)=seriesBase S := by
    apply Polynomial.ringHom_ext
    · intro k
      simp [seriesBase,rescale_C]
    · simp [seriesBase,hS]
  exact congrArg (fun f : K[X]→+*PowerSeries K => f p) H
noncomputable def ramifiedSeriesValue (p : ActualAffine K) (S Z : PowerSeries K) : PowerSeries K :=
  seriesBase S (normalEquiv p 0)+seriesBase S (normalEquiv p 1)*Z+seriesBase S (normalEquiv p 2)*Z^2
theorem ramifiedSeriesValue_actual (p : ActualAffine K) (S : PowerSeries K)
    (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    actualAffineToRamified S hS p=ramifiedSeriesValue p S PowerSeries.X := by
  have H := normalEquiv_symm (normalEquiv p)
  rw [LinearEquiv.symm_apply_apply] at H
  conv_lhs => rw [H]
  simp [ramifiedSeriesValue,seriesBase,actualAffineToRamified,ramifiedBaseEval,AdjoinRoot.lift_of,AdjoinRoot.lift_root,Fin.sum_univ_succ]
  ring
theorem ramified_norm_factor (p : ActualAffine K) (S : PowerSeries K) (w : K)
    (hw : w^2+w+1=0)
    (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    ramifiedBaseEval S (sectionNorm p)=ramifiedSeriesValue p S PowerSeries.X*
      ramifiedSeriesValue p S (PowerSeries.C w*PowerSeries.X)*
      ramifiedSeriesValue p S ((PowerSeries.C w)^2*PowerSeries.X) := by
  have hw' : (PowerSeries.C w)^2+PowerSeries.C w+1=0 := by
    simpa only [map_add,map_pow,map_one,map_zero] using congrArg (PowerSeries.C : K→+*PowerSeries K) hw
  have h3 : (PowerSeries.C w)^3=1 := by linear_combination (PowerSeries.C w-1)*hw'
  have h4 : (PowerSeries.C w)^4=PowerSeries.C w := by rw [show (4:Nat)=3+1 by decide,pow_add,h3,pow_one,one_mul]
  have hT : (PowerSeries.X : PowerSeries K)^3=ramifiedBaseEval S (rrBottom (K:=K)) := by
    have H := ramified_eval_zero S hS
    unfold actualCurvePoly at H
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] at H
    exact sub_eq_zero.mp H
  unfold sectionNorm ramifiedSeriesValue
  change seriesBase S _=_
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  change (PowerSeries.X : PowerSeries K)^3=seriesBase S rrBottom at hT
  rw [←hT]
  have H := cubicNormSplitRing (seriesBase S (normalEquiv p 0))
    (seriesBase S (normalEquiv p 1)*PowerSeries.X) (seriesBase S (normalEquiv p 2)*PowerSeries.X^2) (PowerSeries.C w) hw'
  rw [show ((PowerSeries.C w)^2*PowerSeries.X)^2=(PowerSeries.C w)^4*PowerSeries.X^2 by ring,h4]
  linear_combination H
theorem ramified_series_rescale (p : ActualAffine K) (S : PowerSeries K) (w : K)
    (hS : PowerSeries.rescale w S=S) :
    PowerSeries.rescale w (ramifiedSeriesValue p S PowerSeries.X)=ramifiedSeriesValue p S (PowerSeries.C w*PowerSeries.X) := by
  unfold ramifiedSeriesValue
  simp only [map_add,map_mul,map_pow,rescale_seriesBase S w hS,PowerSeries.rescale_X]
theorem ramifiedNormOrder (p : ActualAffine K) (a w : K) (S : PowerSeries K)
    (ha : a^6=1) (h0 : PowerSeries.constantCoeff S=a) (hw : w^2+w+1=0)
    (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    (ramifiedBaseEval S (sectionNorm p)).order=3 • (actualAffineToRamified S hS p).order := by
  have hw3 : w^3=1 := by linear_combination (w-1)*hw
  have ha' : a≠0 := by intro e; rw [e] at ha; norm_num at ha
  have hw0 : w≠0 := by intro e; rw [e] at hw3; norm_num at hw3
  have hw23 : (w^2)^3=1 := by rw [show (w^2)^3=(w^3)^2 by ring,hw3,one_pow]
  have hr := ramified_rescale_base a w ha' hw3 S h0 hS
  have hr2 := ramified_rescale_base a (w^2) ha' hw23 S h0 hS
  have o1 := rescale_order (ramifiedSeriesValue p S PowerSeries.X) w hw0
  rw [ramified_series_rescale p S w hr] at o1
  have o2 := rescale_order (ramifiedSeriesValue p S PowerSeries.X) (w^2) (pow_ne_zero _ hw0)
  rw [ramified_series_rescale p S (w^2) hr2,map_pow] at o2
  rw [ramified_norm_factor p S w hw hS,PowerSeries.order_mul,PowerSeries.order_mul,o1,o2,ramifiedSeriesValue_actual]
  simpa only [add_assoc] using (three_nsmul ((ramifiedSeriesValue p S PowerSeries.X).order)).symm
#print axioms ramified_rescale_base
#print axioms ramified_norm_factor
#print axioms ramifiedNormOrder
end RR1296D4ARamifiedNormOrder



