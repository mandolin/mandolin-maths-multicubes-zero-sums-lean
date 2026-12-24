import RR1296Direct522SparseBridge
namespace RR1296Direct522SourceRows0
open RR1296Direct522SparseBridge D6Direct522Data
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem source_row0 : sparseRow 0=(rows[0]?.getD []) := by decide +kernel
#print axioms source_row0
theorem source_row1 : sparseRow 1=(rows[1]?.getD []) := by decide +kernel
#print axioms source_row1
theorem source_row2 : sparseRow 2=(rows[2]?.getD []) := by decide +kernel
#print axioms source_row2
end RR1296Direct522SourceRows0
