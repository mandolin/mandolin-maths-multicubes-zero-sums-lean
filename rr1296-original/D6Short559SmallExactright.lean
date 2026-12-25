import D6Short559SmallData
namespace D6Short559Small
open D6Short559Anchor D6Short559Coeff D6RankTwoCore D6RankTwoSparseCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6RankFourSmallCancel
open D6RankTwo538Det (scalarI dotI ev_dot ev_scalar ev_add)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem small_right_exact (r c:Fin 4):dotI (List.range 4) (BI r.val) (fun j=>CI j c.val)=scalarI (if r=c then DB else 0):=by revert r c;decide +kernel
#print axioms small_right_exact
end D6Short559Small
