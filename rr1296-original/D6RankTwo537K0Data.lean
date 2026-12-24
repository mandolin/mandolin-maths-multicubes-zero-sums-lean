import D6RankTwo537Coeff
namespace D6RankTwo537K0Data
open D6RankTwo537Coeff D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def V0 : Six Int:=⟨⟨(-219936388196204544),176058428482060288,27440630172680192⟩,⟨0,0,0⟩⟩
def W0 : Six Int:=⟨⟨(-69915327283593216),79483481887539200,(-104875840486178816)⟩,⟨0,0,0⟩⟩
theorem v0_exact:vxI 0=V0:=by decide +kernel
theorem w0_exact:wxI 0=W0:=by decide +kernel
#print axioms v0_exact
#print axioms w0_exact
end D6RankTwo537K0Data
