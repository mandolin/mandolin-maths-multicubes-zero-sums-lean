import D6Direct524Sparse
namespace D6Direct524SourceRows1
open D6Direct524Sparse D6Direct524Data
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem source_row3 : sparseRow 3=rows[3]?.getD [] := by rw [r3_exact]; decide +kernel
#print axioms source_row3
theorem source_row4 : sparseRow 4=rows[4]?.getD [] := by rw [r4_exact]; decide +kernel
#print axioms source_row4
theorem source_row5 : sparseRow 5=rows[5]?.getD [] := by rw [r5_exact]; decide +kernel
#print axioms source_row5
end D6Direct524SourceRows1

