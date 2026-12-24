import D6Direct540Source
namespace D6Direct540NewRows
open D6Direct540Source D6Direct540Data
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem raw15:sparseRow 15=rows[15]?.getD []:=by rw [r15_exact];decide +kernel
#print axioms raw15
end D6Direct540NewRows
