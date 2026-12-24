import D6Direct531SourceNew13
namespace D6Direct531SourceNew
open D6Direct531Data D6Direct531Source D6DirectOriginalDenseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem source_sparse15:sparseRow 15=rows[15]?.getD []:=by
 rw [r15_exact];decide +kernel
theorem source_new15 (j:Nat)(hj:j<45):rowAt 15 j=sourceRow 15 j:=by
 unfold rowAt
 rw [←source_sparse15]
 unfold sparseRow denseRow
 rw [lookup_filtered_map _ _ _ List.nodup_range,if_pos (List.mem_range.mpr hj)]
#print axioms source_sparse15
#print axioms source_new15
end D6Direct531SourceNew