import D6Direct554Source
namespace D6Direct554SourceChecks
open D6Direct554Source D6Direct554Data RR1296Portable D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source_row23(j:Fin 51):rowAt 23 j.val=sourceRow 23 j.val:=by revert j;decide +kernel
#print axioms source_row23
end D6Direct554SourceChecks
