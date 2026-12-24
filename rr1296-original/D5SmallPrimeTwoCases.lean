import D5TwoK2Actual
namespace D5SmallPrimeTwoCases
open D5SmallPrimeValuation D5SmallPrimeSplit D5TwoK2Actual
open Polynomial

theorem padic2_kge3_split [Fact (Nat.Prime 2)] (r:ℤ_[2])
    (h:3≤(r+1).valuation)(hN:r+1≠0):
    ∃ j:ℤ_[2],j^2= -r:=by
  have hM: r+1∈(Ideal.span {((2:ℕ):ℤ_[2])^3}:Ideal ℤ_[2]):=
    (PadicInt.mem_span_pow_iff_le_valuation (p:=2) (r+1) hN 3).2 h
  rw [←PadicInt.ker_toZModPow (p:=2) 3,RingHom.mem_ker,map_add,map_one] at hM
  exact padic2_split_mod8 r (eq_neg_of_add_eq_zero_left hM)

/-- Exhaust the actual p=2 local classification used in Lemma fivetest:
    cubic irreducible, quadratic split, or precisely the k=2 case. -/
theorem two_all_cases [Fact (Nat.Prime 2)] (r:ℤ_[2]):
    Irreducible (X^3-C (-(((r:ℚ_[2])^3+1)/4))) ∨
      (∃ j:ℤ_[2],j^2= -r) ∨ ((r+1).valuation=2∧r+1≠0):=by
  by_cases h:PadicInt.toZMod r=0
  · exact Or.inl (padic2_even_cubic r h)
  have hr:PadicInt.toZMod r=1:=D5TwoK2Actual.mod2_unit_eq_one _ h
  by_cases hN:r+1=0
  · right;left
    exact ⟨1,by rw [one_pow,eq_neg_of_add_eq_zero_left hN,neg_neg]⟩
  have h1:1≤(r+1).valuation:=by
    apply (PadicInt.mem_span_pow_iff_le_valuation (p:=2) (r+1) hN 1).1
    rw [pow_one,←PadicInt.maximalIdeal_eq_span_p,←PadicInt.ker_toZMod,RingHom.mem_ker,map_add,map_one,hr]
    change ((2:ℕ):ZMod 2)=0
    rw [ZMod.natCast_eq_zero_iff]
  by_cases hk:(r+1).valuation=1
  · exact Or.inl (padic2_kone_cubic r hk hN)
  by_cases hk2:(r+1).valuation=2
  · exact Or.inr (Or.inr ⟨hk2,hN⟩)
  · exact Or.inr (Or.inl (padic2_kge3_split r (by omega) hN))

#print axioms padic2_kge3_split
#print axioms two_all_cases
end D5SmallPrimeTwoCases
