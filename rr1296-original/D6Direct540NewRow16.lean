import D6Direct540Source
namespace D6Direct540NewRows
open D6Direct540Source D6Direct540Data
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem raw16:sparseRow 16=rows[16]?.getD []:=by rw [r16_exact];decide +kernel
#print axioms raw16
end D6Direct540NewRows
