import RR1296D3Pivot523IntegralData
namespace RR1296D3Pivot523IntegralBlock0
open RR1296D3Pivot523IntegralData D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
theorem left0 : ∀ c:Fin 18, leftDot 0 c.val = diag 0 c.val := by decide +kernel
#print axioms left0
theorem right0 : ∀ c:Fin 18, rightDot 0 c.val = diag 0 c.val := by decide +kernel
#print axioms right0
theorem left1 : ∀ c:Fin 18, leftDot 1 c.val = diag 1 c.val := by decide +kernel
#print axioms left1
theorem right1 : ∀ c:Fin 18, rightDot 1 c.val = diag 1 c.val := by decide +kernel
#print axioms right1
theorem left2 : ∀ c:Fin 18, leftDot 2 c.val = diag 2 c.val := by decide +kernel
#print axioms left2
theorem right2 : ∀ c:Fin 18, rightDot 2 c.val = diag 2 c.val := by decide +kernel
#print axioms right2
end RR1296D3Pivot523IntegralBlock0
