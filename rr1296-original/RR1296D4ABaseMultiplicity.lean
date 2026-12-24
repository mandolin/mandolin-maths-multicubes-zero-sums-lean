import RR1296D4ANormLocalOrders
namespace RR1296D4ABaseMultiplicity
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D3ActualFiniteSection RR1296D3ActualRamifiedSection RR1296D3QuarticJets
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def seriesBase (S : PowerSeries K) : K[X]→+*PowerSeries K :=
  Polynomial.eval₂RingHom PowerSeries.C S
theorem seriesBase_constant (S : PowerSeries K) (a : K) (ha : PowerSeries.constantCoeff S=a) :
    PowerSeries.constantCoeff.comp (seriesBase S)=Polynomial.evalRingHom a := by
  apply Polynomial.ringHom_ext
  · intro k
    simp [seriesBase]
  · simp [seriesBase,ha]
theorem seriesBase_multiplicity (p : K[X]) (hp : p≠0) (S : PowerSeries K) (a : K)
    (ha : PowerSeries.constantCoeff S=a) :
    (seriesBase S p).order=p.rootMultiplicity a • (S-PowerSeries.C a).order := by
  obtain ⟨q,hq,hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have hqc : q.eval a≠0 := fun h => hn (dvd_iff_isRoot.mpr h)
  have hqu : PowerSeries.constantCoeff (seriesBase S q)≠0 := by
    have H := congrArg (fun f : K[X]→+*K => f q) (seriesBase_constant S a ha)
    exact fun h => hqc (H.symm.trans h)
  have hqo : (seriesBase S q).order=0 := by
    by_contra h
    exact hqu (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h)
  conv_lhs => rw [hq]
  rw [map_mul,map_pow,map_sub,PowerSeries.order_mul,PowerSeries.order_pow,hqo,add_zero]
  simp [seriesBase]
theorem finiteBase_rootMultiplicity (p : K[X]) (hp : p≠0) (a : K) :
    (finiteBaseEval a p).order=(p.rootMultiplicity a : ℕ∞) := by
  have H := seriesBase_multiplicity p hp (localS a) a (localS_coeff_zero a)
  change (finiteBaseEval a p).order = _ at H
  rw [show localS a-PowerSeries.C a=(PowerSeries.X : PowerSeries K) by unfold localS; ring,
      PowerSeries.order_X,nsmul_one] at H
  exact H
theorem ramified_base_uniformizer_order (a : K) (ha : a^6=1) (S : PowerSeries K)
    (hS0 : PowerSeries.constantCoeff S=a) (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    (S-PowerSeries.C a).order=3 := by
  let A := PowerSeries.C a
  let Q := S^5+S^4*A+S^3*A^2+S^2*A^3+S*A^4+A^5
  have ha0 : a≠0 := by intro e; rw [e] at ha; norm_num at ha
  have hA : A^6=1 := by unfold A; rw [←map_pow,ha,map_one]
  have hQ : (S-A)*Q=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3 := by
    unfold Q
    linear_combination hS-hA
  have hQc : PowerSeries.constantCoeff Q=6*a^5 := by
    unfold Q A
    simp only [map_add,map_mul,map_pow,PowerSeries.constantCoeff_C,hS0]
    ring
  have hQ0 : Q.order=0 := by
    by_contra h
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha0) (hQc.symm.trans (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h))
  have h40 : (PowerSeries.C (4:K)).order=0 := by
    by_contra h
    have H := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h
    rw [PowerSeries.constantCoeff_C] at H
    norm_num at H
  have H := congrArg PowerSeries.order hQ
  rw [PowerSeries.order_mul,PowerSeries.order_mul,hQ0,h40,add_zero,zero_add,PowerSeries.order_X_pow] at H
  exact H
theorem ramifiedBase_rootMultiplicity (p : K[X]) (hp : p≠0) (a : K) (ha : a^6=1) (S : PowerSeries K)
    (hS0 : PowerSeries.constantCoeff S=a) (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    (ramifiedBaseEval S p).order=p.rootMultiplicity a • (3:ℕ∞) := by
  have H := seriesBase_multiplicity p hp S a hS0
  rw [ramified_base_uniformizer_order a ha S hS0 hS] at H
  exact H
#print axioms seriesBase_multiplicity
#print axioms finiteBase_rootMultiplicity
#print axioms ramified_base_uniformizer_order
#print axioms ramifiedBase_rootMultiplicity
end RR1296D4ABaseMultiplicity
