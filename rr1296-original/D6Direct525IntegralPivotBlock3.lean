import D6Direct525IntegralPivotData
namespace D6Direct525IntegralPivotBlock3
open D6Direct525IntegralPivotData D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
theorem left9 : ∀ c:Fin 21,leftDot 9 c.val=diag 9 c.val:=by decide +kernel
#print axioms left9
theorem right9 : ∀ c:Fin 21,rightDot 9 c.val=diag 9 c.val:=by decide +kernel
#print axioms right9
theorem left10 : ∀ c:Fin 21,leftDot 10 c.val=diag 10 c.val:=by decide +kernel
#print axioms left10
theorem right10 : ∀ c:Fin 21,rightDot 10 c.val=diag 10 c.val:=by decide +kernel
#print axioms right10
theorem left11 : ∀ c:Fin 21,leftDot 11 c.val=diag 11 c.val:=by decide +kernel
#print axioms left11
theorem right11 : ∀ c:Fin 21,rightDot 11 c.val=diag 11 c.val:=by decide +kernel
#print axioms right11
end D6Direct525IntegralPivotBlock3

