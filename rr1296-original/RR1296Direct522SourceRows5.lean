import RR1296Direct522SparseBridge
namespace RR1296Direct522SourceRows5
open RR1296Direct522SparseBridge D6Direct522Data
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem source_row15 : sparseRow 15=(rows[15]?.getD []) := by decide +kernel
#print axioms source_row15
theorem source_row16 : sparseRow 16=(rows[16]?.getD []) := by decide +kernel
#print axioms source_row16
theorem source_row17 : sparseRow 17=(rows[17]?.getD []) := by decide +kernel
#print axioms source_row17
end RR1296Direct522SourceRows5
