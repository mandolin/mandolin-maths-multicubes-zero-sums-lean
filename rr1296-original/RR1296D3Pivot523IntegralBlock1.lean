import RR1296D3Pivot523IntegralData
namespace RR1296D3Pivot523IntegralBlock1
open RR1296D3Pivot523IntegralData D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
theorem left3 : ∀ c:Fin 18, leftDot 3 c.val = diag 3 c.val := by decide +kernel
#print axioms left3
theorem right3 : ∀ c:Fin 18, rightDot 3 c.val = diag 3 c.val := by decide +kernel
#print axioms right3
theorem left4 : ∀ c:Fin 18, leftDot 4 c.val = diag 4 c.val := by decide +kernel
#print axioms left4
theorem right4 : ∀ c:Fin 18, rightDot 4 c.val = diag 4 c.val := by decide +kernel
#print axioms right4
theorem left5 : ∀ c:Fin 18, leftDot 5 c.val = diag 5 c.val := by decide +kernel
#print axioms left5
theorem right5 : ∀ c:Fin 18, rightDot 5 c.val = diag 5 c.val := by decide +kernel
#print axioms right5
end RR1296D3Pivot523IntegralBlock1
