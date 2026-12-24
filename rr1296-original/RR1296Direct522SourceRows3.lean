import RR1296Direct522SparseBridge
namespace RR1296Direct522SourceRows3
open RR1296Direct522SparseBridge D6Direct522Data
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem source_row9 : sparseRow 9=(rows[9]?.getD []) := by decide +kernel
#print axioms source_row9
theorem source_row10 : sparseRow 10=(rows[10]?.getD []) := by decide +kernel
#print axioms source_row10
theorem source_row11 : sparseRow 11=(rows[11]?.getD []) := by decide +kernel
#print axioms source_row11
end RR1296Direct522SourceRows3
