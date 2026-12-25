import D6Direct550Source
namespace D6Direct550SourceChecks
open D6Direct550Source D6Direct550Data RR1296Portable D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source_row19(j:Fin 48):rowAt 19 j.val=sourceRow 19 j.val:=by revert j;decide +kernel
#print axioms source_row19
end D6Direct550SourceChecks
