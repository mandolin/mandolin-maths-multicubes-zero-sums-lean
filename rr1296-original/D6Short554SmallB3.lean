import D6Short554SmallData
namespace D6Short554Small
open D6Short554Anchor D6Short554Coeff D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6RankFourSmallCancel
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem B3_exact (c:Fin 4):BR 3 c.val=BI 3 c.val:=by revert c;decide +kernel
#print axioms B3_exact
end D6Short554Small
