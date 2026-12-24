import RR1296D3Pivot522IntegralData
namespace RR1296D3Pivot522IntegralBlock4
open RR1296D3Pivot522IntegralData D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
theorem left12 : ∀ c:Fin 18, leftDot 12 c.val = diag 12 c.val := by decide +kernel
#print axioms left12
theorem right12 : ∀ c:Fin 18, rightDot 12 c.val = diag 12 c.val := by decide +kernel
#print axioms right12
theorem left13 : ∀ c:Fin 18, leftDot 13 c.val = diag 13 c.val := by decide +kernel
#print axioms left13
theorem right13 : ∀ c:Fin 18, rightDot 13 c.val = diag 13 c.val := by decide +kernel
#print axioms right13
theorem left14 : ∀ c:Fin 18, leftDot 14 c.val = diag 14 c.val := by decide +kernel
#print axioms left14
theorem right14 : ∀ c:Fin 18, rightDot 14 c.val = diag 14 c.val := by decide +kernel
#print axioms right14
end RR1296D3Pivot522IntegralBlock4
