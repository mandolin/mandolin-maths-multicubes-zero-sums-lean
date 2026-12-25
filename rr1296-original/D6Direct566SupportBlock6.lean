import D6DirectOriginalDenseCore
import D6Direct566IntegralPivotData
namespace D6Direct566Supports
open D6DirectOriginalDenseCore D6Direct566IntegralPivotData
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem left30:supportOK 33 (CRow 30):=by decide +kernel
theorem right30:supportOK 33 ((ARow 30).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left30
#print axioms right30
theorem left31:supportOK 33 (CRow 31):=by decide +kernel
theorem right31:supportOK 33 ((ARow 31).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left31
#print axioms right31
theorem left32:supportOK 33 (CRow 32):=by decide +kernel
theorem right32:supportOK 33 ((ARow 32).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left32
#print axioms right32
end D6Direct566Supports
