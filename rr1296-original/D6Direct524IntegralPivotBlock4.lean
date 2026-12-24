import D6Direct524IntegralPivotData
namespace D6Direct524IntegralPivotBlock4
open D6Direct524IntegralPivotData D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
theorem left12 : ∀ c:Fin 21,leftDot 12 c.val=diag 12 c.val:=by decide +kernel
#print axioms left12
theorem right12 : ∀ c:Fin 21,rightDot 12 c.val=diag 12 c.val:=by decide +kernel
#print axioms right12
theorem left13 : ∀ c:Fin 21,leftDot 13 c.val=diag 13 c.val:=by decide +kernel
#print axioms left13
theorem right13 : ∀ c:Fin 21,rightDot 13 c.val=diag 13 c.val:=by decide +kernel
#print axioms right13
theorem left14 : ∀ c:Fin 21,leftDot 14 c.val=diag 14 c.val:=by decide +kernel
#print axioms left14
theorem right14 : ∀ c:Fin 21,rightDot 14 c.val=diag 14 c.val:=by decide +kernel
#print axioms right14
end D6Direct524IntegralPivotBlock4

