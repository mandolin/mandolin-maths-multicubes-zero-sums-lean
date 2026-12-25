import D6DirectOriginalDenseCore
import D6Direct566IntegralPivotData
namespace D6Direct566Supports
open D6DirectOriginalDenseCore D6Direct566IntegralPivotData
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem left10:supportOK 33 (CRow 10):=by decide +kernel
theorem right10:supportOK 33 ((ARow 10).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left10
#print axioms right10
theorem left11:supportOK 33 (CRow 11):=by decide +kernel
theorem right11:supportOK 33 ((ARow 11).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left11
#print axioms right11
theorem left12:supportOK 33 (CRow 12):=by decide +kernel
theorem right12:supportOK 33 ((ARow 12).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left12
#print axioms right12
theorem left13:supportOK 33 (CRow 13):=by decide +kernel
theorem right13:supportOK 33 ((ARow 13).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left13
#print axioms right13
theorem left14:supportOK 33 (CRow 14):=by decide +kernel
theorem right14:supportOK 33 ((ARow 14).filter (fun z=>decide (z.1<33))):=by decide +kernel
#print axioms left14
#print axioms right14
end D6Direct566Supports
