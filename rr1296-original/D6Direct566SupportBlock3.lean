import D6DirectOriginalDenseCore
import D6Direct566IntegralPivotData
namespace D6Direct566Supports
open D6DirectOriginalDenseCore D6Direct566IntegralPivotData
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem left15:supportOK 33 (CRow 15):=by decide +kernel
theorem right15:supportOK 33 ((ARow 15).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left15
#print axioms right15
theorem left16:supportOK 33 (CRow 16):=by decide +kernel
theorem right16:supportOK 33 ((ARow 16).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left16
#print axioms right16
theorem left17:supportOK 33 (CRow 17):=by decide +kernel
theorem right17:supportOK 33 ((ARow 17).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left17
#print axioms right17
theorem left18:supportOK 33 (CRow 18):=by decide +kernel
theorem right18:supportOK 33 ((ARow 18).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left18
#print axioms right18
theorem left19:supportOK 33 (CRow 19):=by decide +kernel
theorem right19:supportOK 33 ((ARow 19).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left19
#print axioms right19
end D6Direct566Supports
