import RR1296Direct522SparseBridge
namespace RR1296Direct522SourceRows2
open RR1296Direct522SparseBridge D6Direct522Data
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem source_row6 : sparseRow 6=(rows[6]?.getD []) := by decide +kernel
#print axioms source_row6
theorem source_row7 : sparseRow 7=(rows[7]?.getD []) := by decide +kernel
#print axioms source_row7
theorem source_row8 : sparseRow 8=(rows[8]?.getD []) := by decide +kernel
#print axioms source_row8
end RR1296Direct522SourceRows2
