import D6Direct547Source
namespace D6Direct547SourceChecks
open D6Direct547Source D6Direct547Data RR1296Portable D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source_row18(j:Fin 48):rowAt 18 j.val=sourceRow 18 j.val:=by revert j;decide +kernel
#print axioms source_row18
end D6Direct547SourceChecks
