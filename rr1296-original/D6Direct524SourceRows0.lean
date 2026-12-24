import D6Direct524Sparse
namespace D6Direct524SourceRows0
open D6Direct524Sparse D6Direct524Data
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem source_row0 : sparseRow 0=rows[0]?.getD [] := by rw [r0_exact]; decide +kernel
#print axioms source_row0
theorem source_row1 : sparseRow 1=rows[1]?.getD [] := by rw [r1_exact]; decide +kernel
#print axioms source_row1
theorem source_row2 : sparseRow 2=rows[2]?.getD [] := by rw [r2_exact]; decide +kernel
#print axioms source_row2
end D6Direct524SourceRows0

