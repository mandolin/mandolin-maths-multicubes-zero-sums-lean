import D6Direct524Sparse
namespace D6Direct524SourceRows2
open D6Direct524Sparse D6Direct524Data
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem source_row6 : sparseRow 6=rows[6]?.getD [] := by rw [r6_exact]; decide +kernel
#print axioms source_row6
theorem source_row7 : sparseRow 7=rows[7]?.getD [] := by rw [r7_exact]; decide +kernel
#print axioms source_row7
theorem source_row8 : sparseRow 8=rows[8]?.getD [] := by rw [r8_exact]; decide +kernel
#print axioms source_row8
end D6Direct524SourceRows2

