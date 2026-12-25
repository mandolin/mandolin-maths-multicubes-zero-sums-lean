import D6DirectOriginalDenseCore
import D6Direct562IntegralPivotData
namespace D6Direct562Supports
open D6DirectOriginalDenseCore D6Direct562IntegralPivotData
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem left25:supportOK 30 (CRow 25):=by decide +kernel
theorem right25:supportOK 30 ((ARow 25).filter (fun z=>decide (z.1<30))):=by decide +kernel
#print axioms left25
#print axioms right25
theorem left26:supportOK 30 (CRow 26):=by decide +kernel
theorem right26:supportOK 30 ((ARow 26).filter (fun z=>decide (z.1<30))):=by decide +kernel
#print axioms left26
#print axioms right26
theorem left27:supportOK 30 (CRow 27):=by decide +kernel
theorem right27:supportOK 30 ((ARow 27).filter (fun z=>decide (z.1<30))):=by decide +kernel
#print axioms left27
#print axioms right27
theorem left28:supportOK 30 (CRow 28):=by decide +kernel
theorem right28:supportOK 30 ((ARow 28).filter (fun z=>decide (z.1<30))):=by decide +kernel
#print axioms left28
#print axioms right28
theorem left29:supportOK 30 (CRow 29):=by decide +kernel
theorem right29:supportOK 30 ((ARow 29).filter (fun z=>decide (z.1<30))):=by decide +kernel
#print axioms left29
#print axioms right29
end D6Direct562Supports
