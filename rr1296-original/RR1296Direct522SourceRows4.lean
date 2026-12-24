import RR1296Direct522SparseBridge
namespace RR1296Direct522SourceRows4
open RR1296Direct522SparseBridge D6Direct522Data
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
theorem source_row12 : sparseRow 12=(rows[12]?.getD []) := by decide +kernel
#print axioms source_row12
theorem source_row13 : sparseRow 13=(rows[13]?.getD []) := by decide +kernel
#print axioms source_row13
theorem source_row14 : sparseRow 14=(rows[14]?.getD []) := by decide +kernel
#print axioms source_row14
end RR1296Direct522SourceRows4
