import D6SourceCoefficientAtlas75AllUnique
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial
noncomputable section
variable {σ:Type*}[DecidableEq σ]
def fixedCoeffQuot (k:ℤ)(p:MvPolynomial σ ℤ):MvPolynomial σ ℤ:=
 ∑ d∈p.support,monomial d (p.coeff d/k)
theorem fixedCoeffQuot_coeff (k:ℤ)(p:MvPolynomial σ ℤ)(m:σ→₀ℕ):
 (fixedCoeffQuot k p).coeff m=p.coeff m/k:=by
 unfold fixedCoeffQuot
 simp only [coeff_sum,coeff_monomial,Finset.sum_ite_eq']
 by_cases h:m∈p.support
 · simp [h]
 · have hm:p.coeff m=0:=notMem_support_iff.mp h
   simp [h,hm]
theorem fixedCoeffQuot_exact (k:ℤ)(p:MvPolynomial σ ℤ)(hk:C k∣p):
 C k*fixedCoeffQuot k p=p:=by
 ext m
 rw [coeff_C_mul,fixedCoeffQuot_coeff,mul_comm]
 exact Int.ediv_mul_cancel ((C_dvd_iff_dvd_coeff k p).mp hk m)
theorem fixedCoeffQuot_unique (k:ℤ)(p q:MvPolynomial σ ℤ)(hk:k≠0)(h:C k*q=p):
 fixedCoeffQuot k p=q:=by
 apply mul_left_cancel₀ (show (C k:MvPolynomial σ ℤ)≠0 from fun he=>hk (C_injective σ ℤ (he.trans (map_zero C).symm)))
 rw [h,fixedCoeffQuot_exact k p ⟨q,h.symm⟩]
theorem fixedCoeffQuot_eval_exact (k:ℤ)(p:MvPolynomial σ ℤ)(hk:C k∣p)(hn:k≠0)(v:σ→ℤ):
 MvPolynomial.eval v (fixedCoeffQuot k p)=MvPolynomial.eval v p/k:=by
 have he:=congrArg (MvPolynomial.eval v) (fixedCoeffQuot_exact k p hk)
 simp only [map_mul,eval_C] at he
 have hd:k∣MvPolynomial.eval v p:=⟨_,he.symm⟩
 apply mul_left_cancel₀ hn
 rw [he,mul_comm k _,Int.ediv_mul_cancel hd]
#print axioms fixedCoeffQuot_coeff
#print axioms fixedCoeffQuot_exact
#print axioms fixedCoeffQuot_unique
#print axioms fixedCoeffQuot_eval_exact
end
end AtlasD6CoefficientActual

