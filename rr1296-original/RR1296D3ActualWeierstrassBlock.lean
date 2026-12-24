import RR1296D3ActualWeierstrassRows
import RR1296D3ActualWeierstrassRoots
namespace RR1296D3ActualWeierstrassBlock
open Polynomial Multicubes RR1296D3ActualWeierstrassGeometry RR1296D3ActualWeierstrassRows
open RR1296D3ActualWeierstrassRoots RR1296D3QuarticJets RR1296D3Bridge
open RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace RR1296D3ActualFiniteSection
open RR1296D3InfinityLeadingNonCancellation RR1296D3BranchUnique
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem weier_six_rows_iff (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (g : Nat) (hg : g=2 ∨ g=3) (hu : u^3=2) (hi : i^2= -1) :
    (∀ h<6, ∑ j, rrChartEntry u i x y (rrN b) (g,h)
        ((rrMonomials (rrN b)).getD j.val (0,0))*v j=0) ↔
      ∀ w ∈ (weierD u i g).roots, ∀ s : K, s^3=2*w^3 →
        (∑ j, v j*s^(pickedMonomial b j).1*(s*w)^(pickedMonomial b j).2)=0 := by
  simp_rw [weier_row_coeff u i x y b v g hg]
  have H : (∀ h<6, ((weierResidue b v (h/2)) %ₘ
      weierD u i g).coeff (h%2)=0) ↔ ∀ r : Fin 3, weierD u i g ∣ weierResidue b v r.val := by
    constructor
    · intro hh r
      apply (coeffs_modByMonic_iff_dvd (weier_degree_monic u i g).1
        (weier_degree_monic u i g).2).mp
      intro k hk
      have H := hh (2*r.val+k) (by omega)
      have h1 : (2*r.val+k)/2=r.val := by omega
      have h2 : (2*r.val+k)%2=k := by omega
      rwa [h1,h2] at H
    · intro hh h hlt
      let r : Fin 3 := ⟨h/2,by omega⟩
      exact (coeffs_modByMonic_iff_dvd (weier_degree_monic u i g).1
        (weier_degree_monic u i g).2).mpr (hh r) _ (by omega)
  rw [H]
  simp_rw [dvd_iff_eval_on_distinct_roots (IsAlgClosed.splits _) (weier_roots_nodup u i g hu hi) (weier_degree_monic u i g).1.ne_zero]
  constructor
  · intro hh w hw s hs
    rw [weier_value_grouped b v s w hs]
    exact Finset.sum_eq_zero fun r _ => by rw [hh r w hw,mul_zero]
  · intro hh r w hw
    have hW := weier_root_sixth u i w g hu hi (Polynomial.isRoot_of_mem_roots hw)
    have hw0 : w≠0 := by intro h; rw [h] at hW; norm_num at hW
    have hq : (2:K)*w^3≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hw0)
    let c : Fin 3 → K := fun r => (weierResidue b v r.val).eval w
    apply cubic_eval_zero_coeffs (2*w^3) hq c _ r
    intro s hs
    have H := hh w hw s hs
    rw [weier_value_grouped b v s w hs] at H
    rw [Fin.sum_univ_three] at H
    change s^(0:Nat)*c 0+s^(1:Nat)*c 1+s^(2:Nat)*c 2=0 at H
    simp only [leadingPolynomial,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    linear_combination H
theorem actual_weier_local_order (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (s w : K) (Z : PowerSeries K) (hz : PowerSeries.constantCoeff Z=s*w)
    (hc : PowerSeries.C (4:K)*Z^3=localS s^6-1) :
    (PowerSeries.X : PowerSeries K) ∣ actualAffineToFinite s Z hc (actualColumnPoleSpaceEquiv b v).val ↔
        (∑ j, v j*s^(pickedMonomial b j).1*(s*w)^(pickedMonomial b j).2)=0 := by
  rw [actual_column_finite_eval,←pow_one (PowerSeries.X : PowerSeries K),PowerSeries.X_pow_dvd_iff]
  have H : PowerSeries.constantCoeff (fullFormalSection b v s Z)=
      ∑ j, v j*s^(pickedMonomial b j).1*(s*w)^(pickedMonomial b j).2 := by
    simp [fullFormalSection,localS_coeff_zero,hz]
  constructor
  · intro hh
    have h := hh 0 (by decide)
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply,H] at h
  · intro hh k hk
    have he : k=0 := by omega
    subst k
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply,H]
def weierVanishing (u i : K) (g : Nat) (p : ActualAffine K) : Prop :=
  ∀ w ∈ (weierD u i g).roots, ∀ s : K, s^3=2*w^3 →
    ∀ Z : PowerSeries K, PowerSeries.constantCoeff Z=s*w →
      ∀ hc : PowerSeries.C (4:K)*Z^3=localS s^6-1,
        (PowerSeries.X : PowerSeries K) ∣ actualAffineToFinite s Z hc p
theorem actual_weier_six_iff (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K)
    (g : Nat) (hg : g=2 ∨ g=3) (hu : u^3=2) (hi : i^2= -1) :
    (∀ h<6, ∑ j, rrChartEntry u i x y (rrN b) (g,h)
        ((rrMonomials (rrN b)).getD j.val (0,0))*v j=0) ↔
      weierVanishing u i g (actualColumnPoleSpaceEquiv b v).val := by
  rw [weier_six_rows_iff u i x y b v g hg hu hi]
  constructor
  · intro hh w hw s hs Z hz hc
    exact (actual_weier_local_order b v s w Z hz hc).mpr (hh w hw s hs)
  · intro hh w hw s hs
    have H := actual_weier_point u i w s g hu hi (Polynomial.isRoot_of_mem_roots hw) hs
    obtain ⟨Z,hZ,_⟩ := actual_curve_series_exists_unique s (s*w) (by norm_num) (by norm_num) H.2 H.1
    exact (actual_weier_local_order b v s w Z hZ.1 hZ.2).mp (hh w hw s hs Z hZ.1 hZ.2)
#print axioms weier_six_rows_iff
#print axioms actual_weier_six_iff
end RR1296D3ActualWeierstrassBlock

