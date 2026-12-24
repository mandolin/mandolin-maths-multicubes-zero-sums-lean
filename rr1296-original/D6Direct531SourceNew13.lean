import D6Direct531Source
import D6DirectOriginalDenseCore
namespace D6Direct531SourceNew
open D6Direct531Data D6Direct531Source D6DirectOriginalDenseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def denseRow (r:Nat):List (Nat×Six Int):=(List.range 45).map (fun j=>(j,sourceRow r j))
def sparseRow (r:Nat):List (Nat×Six Int):=(denseRow r).filter (fun z=>!decide (z.2=(zero6:Six Int)))
theorem source_sparse13:sparseRow 13=rows[13]?.getD []:=by
 rw [r13_exact];decide +kernel
theorem source_new13 (j:Nat)(hj:j<45):rowAt 13 j=sourceRow 13 j:=by
 unfold rowAt
 rw [←source_sparse13]
 unfold sparseRow denseRow
 rw [lookup_filtered_map _ _ _ List.nodup_range,if_pos (List.mem_range.mpr hj)]
#print axioms source_sparse13
#print axioms source_new13
end D6Direct531SourceNew