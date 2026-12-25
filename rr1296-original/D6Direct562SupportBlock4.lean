import D6DirectOriginalDenseCore
import D6Direct562IntegralPivotData
namespace D6Direct562Supports
open D6DirectOriginalDenseCore D6Direct562IntegralPivotData
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem left20:supportOK 30 (CRow 20):=by decide +kernel
theorem right20:supportOK 30 ((ARow 20).filter (fun z=>decide (z.1<30))):=by decide +kernel
#print axioms left20
#print axioms right20
theorem left21:supportOK 30 (CRow 21):=by decide +kernel
theorem right21:supportOK 30 ((ARow 21).filter (fun z=>decide (z.1<30))):=by decide +kernel
#print axioms left21
#print axioms right21
theorem left22:supportOK 30 (CRow 22):=by decide +kernel
theorem right22:supportOK 30 ((ARow 22).filter (fun z=>decide (z.1<30))):=by decide +kernel
#print axioms left22
#print axioms right22
theorem left23:supportOK 30 (CRow 23):=by decide +kernel
theorem right23:supportOK 30 ((ARow 23).filter (fun z=>decide (z.1<30))):=by decide +kernel
#print axioms left23
#print axioms right23
theorem left24:supportOK 30 (CRow 24):=by decide +kernel
theorem right24:supportOK 30 ((ARow 24).filter (fun z=>decide (z.1<30))):=by decide +kernel
#print axioms left24
#print axioms right24
end D6Direct562Supports
