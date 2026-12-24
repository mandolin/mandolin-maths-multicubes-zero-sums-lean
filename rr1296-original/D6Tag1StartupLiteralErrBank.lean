import D6Tag1PhysicalInitResidual
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1ActualCRT
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def literalStartupErr34 (low : Fin 6→PT) (k : Fin 34) := bankTape low k.val
theorem literalStartupErr34_read (φ : A→+*K) (d : Fin 364→A) (low : Fin 6→PT)
    (a : Nat→K) (ha : ∀ k : Fin 6,value φ d (low k)=a k.val) :
    pol φ d (literalStartupErr34 low)=∑ k∈Finset.range 6,C (a k)*X^k := by
  have h : pol φ d (literalStartupErr34 low)=pol φ d low :=
    bankPoly_eq_of_coeffs φ d _ _ ((bank_poly_deg φ d low).trans_lt (by decide : 5<34))
      (fun i=>bankTape_coeff φ d low i.val)
  rw [h]
  unfold pol polyOf
  simp only [Function.comp_apply,ha]
  rw [←Fin.sum_univ_eq_sum_range]
#print axioms literalStartupErr34_read
end D6Tag1ActualUpperPorts

