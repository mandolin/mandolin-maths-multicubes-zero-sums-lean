import D5OuterResidueFamily
namespace D5OutsideIntegral
open QuadraticAlgebra D5SixNormBridge D5PhasePolynomial D5PhaseVector D5NormDivisibility
open D5ActualCommonScale D5PhaseSync D5OuterPrecisionRecover
variable {p:ℕ}[Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "S" => PadicInt.subring p

def iq (A:K)(z:Q A):Prop := z.re∈S ∧ z.im∈S

theorem iq_add (A:K)(a b:Q A)(ha:iq A a)(hb:iq A b):iq A (a+b):=by
  exact ⟨(PadicInt.subring p).add_mem ha.1 hb.1,(PadicInt.subring p).add_mem ha.2 hb.2⟩

theorem iq_sub (A:K)(a b:Q A)(ha:iq A a)(hb:iq A b):iq A (a-b):=by
  exact ⟨(PadicInt.subring p).sub_mem ha.1 hb.1,(PadicInt.subring p).sub_mem ha.2 hb.2⟩

theorem iq_mul (A:K)(hA:A∈S)(a b:Q A)(ha:iq A a)(hb:iq A b):iq A (a*b):=by
  constructor
  · simp only [re_mul]
    exact (PadicInt.subring p).add_mem ((PadicInt.subring p).mul_mem ha.1 hb.1) ((PadicInt.subring p).mul_mem ((PadicInt.subring p).mul_mem ((PadicInt.subring p).neg_mem hA) ha.2) hb.2)
  · simp only [im_mul,zero_mul,mul_zero,add_zero]
    exact (PadicInt.subring p).add_mem ((PadicInt.subring p).mul_mem ha.1 hb.2) ((PadicInt.subring p).mul_mem ha.2 hb.1)

theorem iq_star (A:K)(a:Q A)(ha:iq A a):iq A (star a):=by
  constructor
  · simpa only [re_star,zero_mul,add_zero] using ha.1
  · simpa only [im_star] using (PadicInt.subring p).neg_mem ha.2

theorem iq_C (A d:K)(hd:d∈S):iq A (QuadraticAlgebra.C d):=by
  exact ⟨hd,(PadicInt.subring p).zero_mem⟩

theorem iq_pow (A:K)(hA:A∈S)(a:Q A)(ha:iq A a)(n:ℕ):iq A (a^n):=by
  induction n with
  | zero => simpa using (iq_C A 1 (PadicInt.subring p).one_mem)
  | succ n ih => simpa only [pow_succ] using iq_mul A hA _ _ ih ha

#print axioms iq_mul
#print axioms iq_star
#print axioms iq_pow
end D5OutsideIntegral

