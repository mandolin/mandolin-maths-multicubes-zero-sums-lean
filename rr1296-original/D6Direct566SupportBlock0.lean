import D6DirectOriginalDenseCore
import D6Direct566IntegralPivotData
namespace D6Direct566Supports
open D6DirectOriginalDenseCore D6Direct566IntegralPivotData
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem left0:supportOK 33 (CRow 0):=by decide +kernel
theorem right0:supportOK 33 ((ARow 0).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left0
#print axioms right0
theorem left1:supportOK 33 (CRow 1):=by decide +kernel
theorem right1:supportOK 33 ((ARow 1).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left1
#print axioms right1
theorem left2:supportOK 33 (CRow 2):=by decide +kernel
theorem right2:supportOK 33 ((ARow 2).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left2
#print axioms right2
theorem left3:supportOK 33 (CRow 3):=by decide +kernel
theorem right3:supportOK 33 ((ARow 3).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left3
#print axioms right3
theorem left4:supportOK 33 (CRow 4):=by decide +kernel
theorem right4:supportOK 33 ((ARow 4).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left4
#print axioms right4
end D6Direct566Supports
