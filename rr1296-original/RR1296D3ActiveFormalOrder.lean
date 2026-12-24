import RR1296D3ActiveSimpleRoots
import RR1296D3BranchUnique
namespace RR1296D3ActiveFormalOrder
open Multicubes Polynomial RR1296D3Bridge RR1296D3ActiveFiberRemainder
open RR1296D3ActiveCurvePoints RR1296D3ActiveSimpleRoots RR1296D3BranchUnique
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
theorem active_section_eval (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (g : Fin 4) (a : K) :
    (activeSection x y b v g).eval a =
      ∑ j, v j*a^(pickedMonomial b j).1*((rrVariableZ x y g).eval a)^(pickedMonomial b j).2 := by
  simp [activeSection,Polynomial.eval_finset_sum,Polynomial.eval_smul, mul_assoc]
theorem active_order_one_iff_eval (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (g : Fin 4) (a : K) (Z : PowerSeries K)
    (hZ : PowerSeries.constantCoeff Z=(rrVariableZ x y g).eval a) :
    (PowerSeries.X : PowerSeries K) ∣ RR1296D3QuarticJets.fullFormalSection b v a Z ↔
      (activeSection x y b v g).eval a=0 := by
  rw [←pow_one (PowerSeries.X : PowerSeries K), PowerSeries.X_pow_dvd_iff,
    active_section_eval]
  have H : PowerSeries.constantCoeff (RR1296D3QuarticJets.fullFormalSection b v a Z) =
      ∑ j, v j*a^(pickedMonomial b j).1*((rrVariableZ x y g).eval a)^(pickedMonomial b j).2 := by
    simp [RR1296D3QuarticJets.fullFormalSection, RR1296D3QuarticJets.localS_coeff_zero,hZ,mul_assoc]
  constructor
  · intro h
    have hh := h 0 (by decide)
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply,H] at hh
  · intro h k hk
    have e : k=0 := by omega
    subst k
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply,H]
theorem actual_active_root_unique_local_series (x y : Fin 4 → K) (g : Fin 4) (a : K)
    (hg : goodParams x y) (ha : (rrVariableDivisor y g).eval a=0)
    (hn : (rrVariableZ x y g).eval a≠0) :
    ∃! Z : PowerSeries K, PowerSeries.constantCoeff Z=(rrVariableZ x y g).eval a ∧
       PowerSeries.C (4:K)*Z^3=RR1296D3QuarticJets.localS a^6-1 := by
  exact actual_curve_series_exists_unique a _ (by norm_num) (by norm_num) hn
    (active_root_formula x y g a hg ha)
theorem coprime_active_supports (x y : Fin 4 → K) (g g' : Fin 4) (a : K)
    (hcop : IsCoprime (rrVariableDivisor y g) (rrVariableDivisor y g'))
    (ha : (rrVariableDivisor y g).eval a=0) :
    (rrVariableDivisor y g').eval a≠0 := by
  intro hb
  obtain ⟨P,Q,h⟩ := hcop
  have H := congrArg (Polynomial.eval a) h
  simp [ha,hb] at H
#print axioms active_section_eval
#print axioms active_order_one_iff_eval
#print axioms actual_active_root_unique_local_series
#print axioms coprime_active_supports
end RR1296D3ActiveFormalOrder