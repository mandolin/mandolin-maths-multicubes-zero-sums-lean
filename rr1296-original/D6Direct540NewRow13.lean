import D6Direct540Source
namespace D6Direct540NewRows
open D6Direct540Source D6Direct540Data
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem raw13:sparseRow 13=rows[13]?.getD []:=by rw [r13_exact];decide +kernel
#print axioms raw13
end D6Direct540NewRows
