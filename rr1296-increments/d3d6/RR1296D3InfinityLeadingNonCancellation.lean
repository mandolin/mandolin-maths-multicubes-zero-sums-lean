import RR1296D3ActualAffineNormalForm
namespace RR1296D3InfinityLeadingNonCancellation
open Polynomial RR1296D3QuarticJets
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def infinityResiduePoly : Polynomial K := X^3-C (1/4:K)
theorem infinityResidue_monic : (infinityResiduePoly (K:=K)).Monic :=
  monic_X_pow_sub_C _ (by decide)
theorem infinityResidue_degree : (infinityResiduePoly (K:=K)).natDegree=3 :=
  natDegree_X_pow_sub_C
theorem infinityResidue_nodup : (infinityResiduePoly (K:=K)).roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra h
  have ht : 1 < (infinityResiduePoly (K:=K)).rootMultiplicity a := by
    rw [←(infinityResiduePoly (K:=K)).count_roots]
    omega
  obtain ⟨ha,hda⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot
    (infinityResidue_monic (K:=K)).ne_zero).mp ht
  change (X^3-C (1/4:K)).eval a=0 at ha
  simp only [eval_sub,eval_pow,eval_X,eval_C] at ha
  change (X^3-C (1/4:K)).derivative.eval a=0 at hda
  simp [derivative_sub,derivative_pow,derivative_C] at hda
  have ha0 : a≠0 := by intro H; rw [H] at ha; norm_num at ha
  exact ha0 hda
noncomputable def leadingPolynomial (c : Fin 3 → K) : Polynomial K :=
  C (c 0)+C (c 1)*X+C (c 2)*X^2
theorem leadingPolynomial_degree (c : Fin 3 → K) : (leadingPolynomial c).natDegree ≤ 2 := by
  unfold leadingPolynomial
  have h1 : (C (c 1)*X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have h2 : (C (c 2)*X^2).natDegree ≤ 2 := natDegree_mul_le.trans (by simp)
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp) (h1.trans (by decide)))) h2)
theorem leadingPolynomial_zero (c : Fin 3 → K) (h : leadingPolynomial c=0) : ∀ j, c j=0 := by
  intro j
  fin_cases j
  · have H := congrArg (fun p : Polynomial K => p.coeff 0) h
    simpa [leadingPolynomial,coeff_add,coeff_C_mul,coeff_X_pow] using H
  · have H := congrArg (fun p : Polynomial K => p.coeff 1) h
    simpa [leadingPolynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X] using H
  · have H := congrArg (fun p : Polynomial K => p.coeff 2) h
    simpa [leadingPolynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X] using H
theorem leading_nonzero_at_some_infinity (c : Fin 3 → K) (hn : ∃ j, c j≠0) :
    ∃ a ∈ (infinityResiduePoly (K:=K)).roots, (leadingPolynomial c).eval a≠0 := by
  classical
  by_contra h
  push_neg at h
  have hd := (dvd_iff_eval_on_distinct_roots (IsAlgClosed.splits _) (infinityResidue_nodup (K:=K))
    (infinityResidue_monic (K:=K)).ne_zero).mpr h
  have hp : leadingPolynomial c≠0 := by
    intro H
    obtain ⟨j,hj⟩ := hn
    exact hj (leadingPolynomial_zero c H j)
  have he := natDegree_le_of_dvd hd hp
  rw [infinityResidue_degree] at he
  have hh := leadingPolynomial_degree c
  omega
theorem weighted_top_nonzero (p : Fin 3 → Polynomial K) (m : Nat)
    (h : ∃ j : Fin 3, (p j).coeff (m-2*j.val)≠0) :
    ∃ a ∈ (infinityResiduePoly (K:=K)).roots,
      (leadingPolynomial (fun j : Fin 3 => (p j).coeff (m-2*j.val))).eval a≠0 :=
  leading_nonzero_at_some_infinity _ h
#print axioms infinityResidue_nodup
#print axioms leading_nonzero_at_some_infinity
#print axioms weighted_top_nonzero
end RR1296D3InfinityLeadingNonCancellation