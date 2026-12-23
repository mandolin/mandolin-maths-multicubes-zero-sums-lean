import D6CleanTag1AllInputs
import D6AtlasNuCore
namespace AtlasD6ActualIntStart
open AtlasD6PhysicalPairLaw AtlasSixBridge AtlasEmbed AtlasIntegralBasis AtlasD6ActualLowerSession AtlasD6ActualCofWitness
lemma qphys_int (v:Fin 137→ℤ) : ∃ z:ℤ, qphys v=(z:ℚ) := by
  obtain ⟨z,hz⟩:=actualOut_int v
  unfold qphys
  rw [hz]
  exact ⟨(newMat z).det,r_integral z⟩
lemma q_actual_int (v:Fin 364→ℤ): ∃ z:ℤ, q v=(z:ℚ) := by
  exact qphys_int (v137 v)
#print axioms qphys_int
#print axioms q_actual_int
end AtlasD6ActualIntStart
