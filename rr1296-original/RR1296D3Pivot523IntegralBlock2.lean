import RR1296D3Pivot523IntegralData
namespace RR1296D3Pivot523IntegralBlock2
open RR1296D3Pivot523IntegralData D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
theorem left6 : ∀ c:Fin 18, leftDot 6 c.val = diag 6 c.val := by decide +kernel
#print axioms left6
theorem right6 : ∀ c:Fin 18, rightDot 6 c.val = diag 6 c.val := by decide +kernel
#print axioms right6
theorem left7 : ∀ c:Fin 18, leftDot 7 c.val = diag 7 c.val := by decide +kernel
#print axioms left7
theorem right7 : ∀ c:Fin 18, rightDot 7 c.val = diag 7 c.val := by decide +kernel
#print axioms right7
theorem left8 : ∀ c:Fin 18, leftDot 8 c.val = diag 8 c.val := by decide +kernel
#print axioms left8
theorem right8 : ∀ c:Fin 18, rightDot 8 c.val = diag 8 c.val := by decide +kernel
#print axioms right8
end RR1296D3Pivot523IntegralBlock2
