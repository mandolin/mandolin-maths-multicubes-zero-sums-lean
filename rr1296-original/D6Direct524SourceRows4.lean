import D6Direct524Sparse
namespace D6Direct524SourceRows4
open D6Direct524Sparse D6Direct524Data
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem source_row12 : sparseRow 12=rows[12]?.getD [] := by rw [r12_exact]; decide +kernel
#print axioms source_row12
theorem source_row13 : sparseRow 13=rows[13]?.getD [] := by rw [r13_exact]; decide +kernel
#print axioms source_row13
theorem source_row14 : sparseRow 14=rows[14]?.getD [] := by rw [r14_exact]; decide +kernel
#print axioms source_row14
end D6Direct524SourceRows4

