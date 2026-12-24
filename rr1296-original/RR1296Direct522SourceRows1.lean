import RR1296Direct522SparseBridge
namespace RR1296Direct522SourceRows1
open RR1296Direct522SparseBridge D6Direct522Data
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem source_row3 : sparseRow 3=(rows[3]?.getD []) := by decide +kernel
#print axioms source_row3
theorem source_row4 : sparseRow 4=(rows[4]?.getD []) := by decide +kernel
#print axioms source_row4
theorem source_row5 : sparseRow 5=(rows[5]?.getD []) := by decide +kernel
#print axioms source_row5
end RR1296Direct522SourceRows1
