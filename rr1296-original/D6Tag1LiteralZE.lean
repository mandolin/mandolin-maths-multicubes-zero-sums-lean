import D6Tag1LiteralPD
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open D6FormalActualPorts
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
def literalZ (H W : Port I A) : Port I A := pMul (pMul (pConst 3) H) W
def literalE (d : I→A) (H K3 K6 q : Port I A) : Port I A :=
  pMul (pSub d (pMul (pMul (pConst 108) (sourcePow H 3)) K3) K6) (sourcePow q 9)
theorem literalZ_value (φ : A→+*K) (d : I→A) (H W : Port I A) :
    value φ d (literalZ H W)=3*value φ d H*value φ d W := by
  simp only [literalZ,value_mul,value_const,map_ofNat]
theorem literalE_value (φ : A→+*K) (d : I→A) (hd : ∀ i,φ (d i)≠0)
    (H K3 K6 q : Port I A) :
    value φ d (literalE d H K3 K6 q)=
      (108*value φ d H ^ 3*value φ d K3-value φ d K6)*value φ d q ^9 := by
  rw [literalE,value_mul,value_pSub φ d hd]
  simp only [value_mul,value_const,map_ofNat,sourcePow_value]
#print axioms literalZ_value
#print axioms literalE_value
end D6Tag1ActualUpperPorts


