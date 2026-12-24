import D6Direct532Source
import D6DirectOriginalDenseCore
namespace D6Direct532SourceNew
open D6Direct532Data D6Direct532Source D6DirectOriginalDenseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def denseRow (r:Nat):List (Nat×Six Int):=(List.range 48).map (fun j=>(j,sourceRow r j))
def sparseRow (r:Nat):List (Nat×Six Int):=(denseRow r).filter (fun z=>!decide (z.2=(zero6:Six Int)))
theorem source_sparse23:sparseRow 23=rows[23]?.getD []:=by
 rw [r23_exact];decide +kernel
theorem source23 (j:Nat)(hj:j<48):rowAt 23 j=sourceRow 23 j:=by
 unfold rowAt
 rw [←source_sparse23]
 unfold sparseRow denseRow
 rw [lookup_filtered_map _ _ _ List.nodup_range,if_pos (List.mem_range.mpr hj)]
#print axioms source_sparse23
#print axioms source23
end D6Direct532SourceNew