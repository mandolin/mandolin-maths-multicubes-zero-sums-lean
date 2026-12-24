import D6Direct524Sparse
namespace D6Direct524SourceRows3
open D6Direct524Sparse D6Direct524Data
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem source_row9 : sparseRow 9=rows[9]?.getD [] := by rw [r9_exact]; decide +kernel
#print axioms source_row9
theorem source_row10 : sparseRow 10=rows[10]?.getD [] := by rw [r10_exact]; decide +kernel
#print axioms source_row10
theorem source_row11 : sparseRow 11=rows[11]?.getD [] := by rw [r11_exact]; decide +kernel
#print axioms source_row11
end D6Direct524SourceRows3

