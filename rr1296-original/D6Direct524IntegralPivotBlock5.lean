import D6Direct524IntegralPivotData
namespace D6Direct524IntegralPivotBlock5
open D6Direct524IntegralPivotData D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
theorem left15 : ∀ c:Fin 21,leftDot 15 c.val=diag 15 c.val:=by decide +kernel
#print axioms left15
theorem right15 : ∀ c:Fin 21,rightDot 15 c.val=diag 15 c.val:=by decide +kernel
#print axioms right15
theorem left16 : ∀ c:Fin 21,leftDot 16 c.val=diag 16 c.val:=by decide +kernel
#print axioms left16
theorem right16 : ∀ c:Fin 21,rightDot 16 c.val=diag 16 c.val:=by decide +kernel
#print axioms right16
theorem left17 : ∀ c:Fin 21,leftDot 17 c.val=diag 17 c.val:=by decide +kernel
#print axioms left17
theorem right17 : ∀ c:Fin 21,rightDot 17 c.val=diag 17 c.val:=by decide +kernel
#print axioms right17
end D6Direct524IntegralPivotBlock5

