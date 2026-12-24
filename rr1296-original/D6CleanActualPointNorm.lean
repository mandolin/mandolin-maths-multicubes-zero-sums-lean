import D6CleanActualCofWitness
import D6Tag1Raw137ToFourSession
namespace AtlasD6ActualPointNorm
open AtlasD6ActualCofWitness D6Tag1ActualUpperPorts D6FormalActualPorts
noncomputable def actual_point_norm {K:Type*}[Field K](v:Fin 137→ℤ)(φ:ℚ→+*K)(d:Fin 364→ℚ)(j:Fin 4) :=
 cofactorPorts_regular φ d (fun i=>(v i:ℚ)) (cofs v) j (actual_witness v j)
noncomputable def actual_raw364_witness (v:Fin 364→ℤ)(j:Fin 4) :=
 actual_witness (fun i=>v ⟨i.val,by omega⟩) j
noncomputable def actual_raw364_point_norm {K:Type*}[Field K](v:Fin 364→ℤ)(φ:ℚ→+*K)(d:Fin 364→ℚ)(j:Fin 4) :=
 cofactorPorts_regular φ d (raw137Of364 (fun i=>(v i:ℚ))) (cofs (fun i=>v ⟨i.val,by omega⟩)) j (actual_raw364_witness v j)
#print axioms actual_point_norm
#print axioms actual_raw364_point_norm
end AtlasD6ActualPointNorm