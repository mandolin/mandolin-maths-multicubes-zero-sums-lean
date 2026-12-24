import RR1296D3ActualWeierstrassGeometry
namespace RR1296D3ActualWeierstrassRoots
open Polynomial Multicubes RR1296D3ActualWeierstrassGeometry RR1296D3InfinityLeadingNonCancellation
open RR1296D3QuarticJets
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem weier_degree_monic (u i : K) (g : Nat) :
    (weierD u i g).Monic ∧ (weierD u i g).natDegree=2 := by
  have hcoeff : (weierD u i g).coeff 2=1 := by
    by_cases hg : g=2 <;> simp [weierD,hg,←map_pow,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_X]
  have hle : (weierD u i g).natDegree≤2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have h0 : k≠0 := by omega
    have h1 : k≠1 := by omega
    have h2 : k≠2 := by omega
    by_cases hg : g=2 <;>
      simp [weierD,hg,←map_pow,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_X,h0,h1,h2,Ne.symm h1,Ne.symm h2] <;> exact Polynomial.coeff_C_of_ne_zero h0
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle hcoeff,natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hcoeff]; exact one_ne_zero)⟩
theorem weier_roots_nodup (u i : K) (g : Nat) (hu : u^3=2) (hi : i^2= -1) :
    (weierD u i g).roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra h
  have ht : 1 < (weierD u i g).rootMultiplicity a := by
    rw [←(weierD u i g).count_roots]
    omega
  obtain ⟨ha,hda⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot (weier_degree_monic u i g).1.ne_zero).mp ht
  change (weierD u i g).eval a=0 at ha
  change (weierD u i g).derivative.eval a=0 at hda
  have hC := center_sixth u i hu hi
  have hc : center u i≠0 := by intro H; rw [H] at hC; norm_num at hC
  by_cases hg : g=2
  · have H := weier_root_sixth u i a g hu hi ha
    have h0 : a≠0 := by intro e; rw [e] at H; norm_num at H
    simp [weierD,hg,derivative_sub,derivative_pow,derivative_C] at hda
    exact h0 hda
  · simp [weierD,hg,derivative_add,derivative_pow,derivative_C,derivative_mul] at hda
    simp [weierD,hg] at ha
    have H : 3*(center u i)^2=0 := by linear_combination 4*ha-(2*a+center u i)*hda
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) H
theorem cubic_roots_nodup (q : K) (hq : q≠0) :
    (X^3-C q : Polynomial K).roots.Nodup := by
  classical
  have hm : (X^3-C q : Polynomial K).Monic := monic_X_pow_sub_C _ (by decide)
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra h
  have ht : 1 < (X^3-C q : Polynomial K).rootMultiplicity a := by
    rw [←(X^3-C q : Polynomial K).count_roots]
    omega
  obtain ⟨ha,hda⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hm.ne_zero).mp ht
  change (X^3-C q : Polynomial K).eval a=0 at ha
  change (X^3-C q : Polynomial K).derivative.eval a=0 at hda
  simp [derivative_sub,derivative_pow,derivative_C] at hda
  simp [hda] at ha
  exact hq ha
theorem cubic_eval_zero_coeffs (q : K) (hq : q≠0) (c : Fin 3 → K)
    (h : ∀ s : K, s^3=q → (leadingPolynomial c).eval s=0) :
    ∀ j, c j=0 := by
  have hm : (X^3-C q : Polynomial K).Monic := monic_X_pow_sub_C _ (by decide)
  have hd : (X^3-C q : Polynomial K) ∣ leadingPolynomial c :=
    (dvd_iff_eval_on_distinct_roots (IsAlgClosed.splits _) (cubic_roots_nodup q hq) hm.ne_zero).mpr
      (fun s hs => h s (by
        have H := Polynomial.isRoot_of_mem_roots hs
        change (X^3-C q : Polynomial K).eval s=0 at H
        simpa using sub_eq_zero.mp (show s^3-q=0 by simpa using H)))
  by_cases h0 : leadingPolynomial c=0
  · exact leadingPolynomial_zero c h0
  · have H := natDegree_le_of_dvd hd h0
    rw [natDegree_X_pow_sub_C] at H
    have H' := leadingPolynomial_degree c
    omega
#print axioms weier_degree_monic
#print axioms weier_roots_nodup
#print axioms cubic_eval_zero_coeffs
end RR1296D3ActualWeierstrassRoots




