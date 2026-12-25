import D6DirectOriginalDenseCore
import D6Direct566IntegralPivotData
namespace D6Direct566Supports
open D6DirectOriginalDenseCore D6Direct566IntegralPivotData
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem left5:supportOK 33 (CRow 5):=by decide +kernel
theorem right5:supportOK 33 ((ARow 5).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left5
#print axioms right5
theorem left6:supportOK 33 (CRow 6):=by decide +kernel
theorem right6:supportOK 33 ((ARow 6).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left6
#print axioms right6
theorem left7:supportOK 33 (CRow 7):=by decide +kernel
theorem right7:supportOK 33 ((ARow 7).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left7
#print axioms right7
theorem left8:supportOK 33 (CRow 8):=by decide +kernel
theorem right8:supportOK 33 ((ARow 8).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left8
#print axioms right8
theorem left9:supportOK 33 (CRow 9):=by decide +kernel
theorem right9:supportOK 33 ((ARow 9).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left9
#print axioms right9
end D6Direct566Supports
