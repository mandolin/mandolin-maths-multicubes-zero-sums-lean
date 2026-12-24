import D6Direct524Sparse
namespace D6Direct524SourceRows6
open D6Direct524Sparse D6Direct524Data
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem source_row18 : sparseRow 18=rows[18]?.getD [] := by rw [r18_exact]; decide +kernel
#print axioms source_row18
theorem source_row19 : sparseRow 19=rows[19]?.getD [] := by rw [r19_exact]; decide +kernel
#print axioms source_row19
theorem source_row20 : sparseRow 20=rows[20]?.getD [] := by rw [r20_exact]; decide +kernel
#print axioms source_row20
end D6Direct524SourceRows6

