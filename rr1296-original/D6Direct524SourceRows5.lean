import D6Direct524Sparse
namespace D6Direct524SourceRows5
open D6Direct524Sparse D6Direct524Data
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem source_row15 : sparseRow 15=rows[15]?.getD [] := by rw [r15_exact]; decide +kernel
#print axioms source_row15
theorem source_row16 : sparseRow 16=rows[16]?.getD [] := by rw [r16_exact]; decide +kernel
#print axioms source_row16
theorem source_row17 : sparseRow 17=rows[17]?.getD [] := by rw [r17_exact]; decide +kernel
#print axioms source_row17
end D6Direct524SourceRows5

