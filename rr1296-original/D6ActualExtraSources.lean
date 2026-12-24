import D6ActualExtraHomog
set_option linter.all false
namespace D6ActualJbase
open Polynomial
variable {A K : Type*} [CommRing A] [CommRing K]
theorem physicalEv_terms (φ : A →+* K) (k c : K) (d : Nat) (p : A[X]) :
    physicalEv φ k c d p =
      ∑ kl ∈ Finset.antidiagonal d, φ (p.coeff kl.1) * k^kl.1 * c^kl.2 := by
  unfold physicalEv Polynomial.homogenize
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro kl _
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_two,mul_assoc]
theorem actual_q_with_homogenized_extras {δ : K} (φ : A →+* Quad K δ)
    (k c : Quad K δ) (w v v2 v3 u e1 e2 : A[X])
    (hw : w.natDegree ≤ 80) (hv : v.natDegree ≤ 80)
    (hv2 : v2.natDegree ≤ 80) (hv3 : v3.natDegree ≤ 80)
    (hu : u.natDegree ≤ 81) (he1 : e1.natDegree ≤ 79) (he2 : e2.natDegree ≤ 79)
    (h1 : v*v-w*v2=u*e1) (h2 : v*v2-w*v3=u*e2) :
    ∀ i, relation (sources (physicalEv φ k c 81 u) (physicalEv φ k c 80 w)
      (physicalEv φ k c 80 v) (physicalEv φ k c 80 v2) (physicalEv φ k c 80 v3)
      (physicalEv φ k c 79 e1) (physicalEv φ k c 79 e2) i) := by
  obtain ⟨h1,h2⟩ := physicalEv_extra φ k c w v v2 v3 u e1 e2 hw hv hv2 hv3 hu he1 he2 h1 h2
  exact actual_extra_q_relations _ _ _ _ _ _ _ h1 h2
#print axioms physicalEv_terms
#print axioms actual_q_with_homogenized_extras
end D6ActualJbase

