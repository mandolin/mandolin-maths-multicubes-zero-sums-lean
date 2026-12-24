import D6Direct531SourceNew13
namespace D6Direct531SourceNew
open D6Direct531Data D6Direct531Source D6DirectOriginalDenseCore D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem source_sparse16:sparseRow 16=rows[16]?.getD []:=by
 rw [r16_exact];decide +kernel
theorem source_new16 (j:Nat)(hj:j<45):rowAt 16 j=sourceRow 16 j:=by
 unfold rowAt
 rw [←source_sparse16]
 unfold sparseRow denseRow
 rw [lookup_filtered_map _ _ _ List.nodup_range,if_pos (List.mem_range.mpr hj)]
#print axioms source_sparse16
#print axioms source_new16
end D6Direct531SourceNew