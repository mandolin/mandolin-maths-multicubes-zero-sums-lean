import D6Direct528IntegralPivotData
namespace D6Direct528IntegralPivotBlock6
open D6Direct528IntegralPivotData D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
theorem left18 : ∀ c:Fin 21,leftDot 18 c.val=diag 18 c.val:=by decide +kernel
#print axioms left18
theorem right18 : ∀ c:Fin 21,rightDot 18 c.val=diag 18 c.val:=by decide +kernel
#print axioms right18
theorem left19 : ∀ c:Fin 21,leftDot 19 c.val=diag 19 c.val:=by decide +kernel
#print axioms left19
theorem right19 : ∀ c:Fin 21,rightDot 19 c.val=diag 19 c.val:=by decide +kernel
#print axioms right19
theorem left20 : ∀ c:Fin 21,leftDot 20 c.val=diag 20 c.val:=by decide +kernel
#print axioms left20
theorem right20 : ∀ c:Fin 21,rightDot 20 c.val=diag 20 c.val:=by decide +kernel
#print axioms right20
end D6Direct528IntegralPivotBlock6

