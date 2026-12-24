import RR1296D4AActualFiniteNormMultiplicity
import RR1296D4ARamifiedNormMultiplicity
namespace RR1296D4AProjectionProduct
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D4AActualSectionNorm RR1296D3ActualFiniteSection RR1296D3ActualRamifiedSection RR1296D3QuarticJets
open RR1296D4ANormLocalOrders RR1296D4AActualFiniteNormMultiplicity RR1296D4ARamifiedNormMultiplicity
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem series_order_lower {f : PowerSeries K} {n : ℕ} (h : (PowerSeries.X : PowerSeries K)^n∣f) :
    (n:ℕ∞)≤f.order := PowerSeries.nat_le_order _ _ (PowerSeries.X_pow_dvd_iff.mp h)
theorem finite_projection_multiplicity_lower (p : ActualAffine K) (a w : K) (Z : PowerSeries K)
    (hp : sectionNorm p≠0) (hw : w^2+w+1=0) (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1)
    (n0 n1 n2 : ℕ)
    (h0 : (PowerSeries.X : PowerSeries K)^n0∣finiteSeriesValue p a Z)
    (h1 : (PowerSeries.X : PowerSeries K)^n1∣finiteSeriesValue p a (PowerSeries.C w*Z))
    (h2 : (PowerSeries.X : PowerSeries K)^n2∣finiteSeriesValue p a ((PowerSeries.C w)^2*Z)) :
    n0+n1+n2≤(sectionNorm p).rootMultiplicity a := by
  have h := add_le_add (add_le_add (series_order_lower h0) (series_order_lower h1)) (series_order_lower h2)
  rw [←actual_finite_norm_multiplicity p a w Z hp hw hZ] at h
  exact_mod_cast h
theorem ramified_projection_multiplicity_lower (p : ActualAffine K) (a w : K) (S : PowerSeries K)
    (hp : sectionNorm p≠0) (ha : a^6=1) (h0 : PowerSeries.constantCoeff S=a) (hw : w^2+w+1=0)
    (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3)
    (n : ℕ) (h : (PowerSeries.X : PowerSeries K)^n∣actualAffineToRamified S hS p) :
    n≤(sectionNorm p).rootMultiplicity a := by
  have hh := series_order_lower h
  rw [←actual_ramified_norm_multiplicity p a w S hp ha h0 hw hS] at hh
  exact_mod_cast hh
noncomputable def projectedFactor (S : Multiset K) : K[X] :=
  (S.map fun a=>X-C a).prod
theorem projectedFactor_monic (S : Multiset K) : (projectedFactor S).Monic := by
  classical
  induction S using Multiset.induction_on with
  | empty => simp [projectedFactor]
  | @cons a S ih =>
    unfold projectedFactor
    rw [Multiset.map_cons,Multiset.prod_cons]
    exact (monic_X_sub_C a).mul ih
theorem projectedFactor_degree (S : Multiset K) : (projectedFactor S).natDegree=S.card := by
  classical
  induction S using Multiset.induction_on with
  | empty => simp [projectedFactor]
  | @cons a S ih =>
    unfold projectedFactor
    rw [Multiset.map_cons,Multiset.prod_cons]
    change ((X-C a)*projectedFactor S).natDegree=(a::ₘS).card
    rw [natDegree_mul (X_sub_C_ne_zero a) (projectedFactor_monic S).ne_zero,
      natDegree_X_sub_C,Multiset.card_cons]
    change 1+(projectedFactor S).natDegree=S.card+1
    omega
theorem projectedFactor_dvd_norm (p : ActualAffine K) (hp : sectionNorm p≠0) (S : Multiset K)
    [DecidableEq K] (h : ∀ a, S.count a≤(sectionNorm p).rootMultiplicity a) :
    projectedFactor S∣sectionNorm p := by
  apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hp S).mpr
  apply Multiset.le_iff_count.mpr
  intro a
  rw [Polynomial.count_roots]
  exact h a
theorem residual_degree_bound (p : ActualAffine K) (hp : sectionNorm p≠0) (S : Multiset K) [DecidableEq K]
    (h : ∀ a, S.count a≤(sectionNorm p).rootMultiplicity a) (m infOrd : ℕ)
    (hm : (sectionNorm p).natDegree+infOrd≤3*m)
    (hE : S.card+infOrd=3*m-9) (h9 : 9≤3*m) :
    ∃ G : K[X], sectionNorm p=projectedFactor S*G ∧ G.natDegree≤9 := by
  obtain ⟨G,hG⟩ := projectedFactor_dvd_norm p hp S h
  refine ⟨G,hG,?_⟩
  have hg : G≠0 := by intro e; rw [hG,e,mul_zero] at hp; exact hp rfl
  rw [hG,natDegree_mul (projectedFactor_monic S).ne_zero hg,projectedFactor_degree] at hm
  omega
#print axioms finite_projection_multiplicity_lower
#print axioms ramified_projection_multiplicity_lower
#print axioms projectedFactor_dvd_norm
#print axioms residual_degree_bound
end RR1296D4AProjectionProduct

