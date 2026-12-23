import RR1296D4B2ActualFourPointRecovery
import D6CleanActualCofWitness
namespace RR1296D4B2ActualCofPortsExact
open RR1296D4B2ActualCofPointIntegers RR1296D4B2ActualFourPointRecovery D6Tag1ActualUpperPorts D6FormalActualPorts AtlasD6ActualCofWitness
lemma exact_port_x (v:Fin 137→ℤ)(j:Fin 4): (cofactorFourPorts (fun i=>(v i:ℚ)) (cofs v)).x j=pConst (actualPoint v j).1 := rfl
lemma exact_port_y (v:Fin 137→ℤ)(j:Fin 4): (cofactorFourPorts (fun i=>(v i:ℚ)) (cofs v)).y j=pConst (actualPoint v j).2.1 := rfl
lemma exact_port_z (v:Fin 137→ℤ)(j:Fin 4): (cofactorFourPorts (fun i=>(v i:ℚ)) (cofs v)).z j=pConst (actualPoint v j).2.2 := rfl
lemma exact_actual_integer_ports (v:Fin 137→ℤ)(j:Fin 4)(Q:ℤ×ℤ×ℤ)(h:actualPoint v j=(((Q.1:ℤ):ℚ),((Q.2.1:ℤ):ℚ),((Q.2.2:ℤ):ℚ))):
 (cofactorFourPorts (fun i=>(v i:ℚ)) (cofs v)).x j=pConst (Q.1:ℚ) ∧
 (cofactorFourPorts (fun i=>(v i:ℚ)) (cofs v)).y j=pConst (Q.2.1:ℚ) ∧
 (cofactorFourPorts (fun i=>(v i:ℚ)) (cofs v)).z j=pConst (Q.2.2:ℚ) := by rw [exact_port_x,exact_port_y,exact_port_z,h];simp
#print axioms exact_actual_integer_ports
end RR1296D4B2ActualCofPortsExact

