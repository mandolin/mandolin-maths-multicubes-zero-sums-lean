import D6Direct532Source
import D6Direct529SourceReuseCore
import D6Direct531OriginalDense
namespace D6Direct532SourceNew
open D6Direct532Data D6Direct532Source D6Direct529SourceReuseCore D6DirectWeightedBasisCore RR1296Portable
open D6Direct529Source (newCol newCol_injective)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem part14:
 (rows[14]?.getD []).filter (fun z=>keepCol 0 z.1)=
 (D6Direct531Data.rows[13]?.getD []).map (fun z=>(newCol 0 z.1,z.2)):=by
 rw [r14_exact,D6Direct531Data.r13_exact]
 decide +kernel
theorem new14 (j:Fin 3):rowAt 14 (hole 0 j.val)=sourceRow 14 (hole 0 j.val):=by
 unfold rowAt
 rw [r14_exact]
 revert j;decide +kernel
theorem source14 (j:Nat)(hj:j<48):rowAt 14 j=sourceRow 14 j:=by
 rcases hole_or_old 0 ⟨j,hj⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
 · change newCol 0 k.val=j at hk
   rw [←hk]
   have E:=lookup_filter_keep (keepCol 0) (newCol 0 k.val) (keep_old 0 k) (rows[14]?.getD [])
   unfold rowAt
   rw [←E,part14,lookup_map_injective (newCol 0) (newCol_injective 0)]
   change D6Direct531Data.rowAt 13 k.val=_
   rw [D6Direct531OriginalDense.rowAt_source 13 k.val (by decide) k.isLt]
   exact (sourceRow_widened 14 k.val (by decide) (by decide) k.isLt).symm
 · change hole 0 k.val=j at hk
   rw [←hk];exact new14 k
#print axioms part14
#print axioms new14
#print axioms source14
end D6Direct532SourceNew