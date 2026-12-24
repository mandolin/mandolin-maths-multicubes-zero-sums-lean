import D6Direct540Source
namespace D6Direct540NewRows
open D6Direct540Source D6Direct540Data
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem raw14:sparseRow 14=rows[14]?.getD []:=by rw [r14_exact];decide +kernel
#print axioms raw14
end D6Direct540NewRows
