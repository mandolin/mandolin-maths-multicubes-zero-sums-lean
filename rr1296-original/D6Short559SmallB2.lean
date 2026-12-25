import D6Short559SmallData
namespace D6Short559Small
open D6Short559Anchor D6Short559Coeff D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6RankFourSmallCancel
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem B2_exact (c:Fin 4):BR 2 c.val=BI 2 c.val:=by revert c;decide +kernel
#print axioms B2_exact
end D6Short559Small
