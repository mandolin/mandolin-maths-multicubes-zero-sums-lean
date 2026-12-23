import D6CleanActualInitialResidual
namespace AtlasD6ActualFibreInputs
open AtlasD6ActualInitialResidual AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6ActualLowerProduct AtlasD6ActualPointNorm AtlasD6ActualLowerBank
open D6ActualVmat D6ActualProjectedTagOne D6PhysicalActualELiteral D6LiteralAdjMV D6LiteralTapes D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualProjective D6PhysicalMovingInputs D6Tag1PhysicalOrchestration
theorem actual_sessionK {K:Type*}[Field K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ):
 FourLowerSession φ (dbank base v) (rawQ v) (q v) (P v) := by
 have h:=actual_session (base181 (base137 base v) v) v
 exact ⟨h.inverse,h.center,(fun j=>actual_raw364_point_norm v φ (dbank base v) j),h.inv167,h.inv169,h.inv171,h.inv173⟩
noncomputable def fibre (base:Fin 364→ℚ)(v:Fin 364→ℤ)(j:Fin 4) :=
 realPackedFibre (dbank base v) (rawQ v) (q v) (P v) (actual_u base v) (actual_i base v) j
noncomputable def actual_fibre_specs {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)
 (hd:∀i,φ (dbank base v i)≠0)(j:Fin 4){n:Nat}(H:Fin n→Port (Fin 364) ℚ)
 (root: dbank base v (supportRead j)=rawQ v (supportRead j)*
   (actualSupportD (dbank base v) (width j-1) (padded (List.ofFn (fibre base v j).D)) (List.ofFn H)).1.num+rawQ v (supportReadNext j)*q v) :=
 realPackedFibre_inputSpecs φ (dbank base v) (rawQ v) hd (q v) (P v) (actual_u base v) (actual_i base v)
 (actual_sessionK φ base v) (exact181 (base137 base v) v) j H root
#print axioms actual_sessionK
#print axioms actual_fibre_specs
end AtlasD6ActualFibreInputs