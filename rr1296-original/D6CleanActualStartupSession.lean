import D6CleanActualStartupValues
import D6Tag1CenteredFixedErrors
namespace AtlasD6ActualStartupSession
open AtlasD6ActualStartupValues AtlasD6ActualLowerSession AtlasD6ActualLowerProduct AtlasD6ActualLowerBank D6Tag1ActualUpperPorts D6PhysicalH0Exact D6FormalActualPorts
noncomputable def base137 (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ :=
 fun i=>if i=137 then rawQ v 137*b (v137 v)+rawQ v 138*q v else if i=139 then rawQ v 139+rawQ v 140*q v else base i
noncomputable def dbank (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ:=bank181 (base137 base v) v
lemma exact137 (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 dbank base v 137=rawQ v 137*b (v137 v)+rawQ v 138*q v := by simp [dbank,bank181,bank,lower,early,base181,base137]
lemma exact139 (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 dbank base v 139=rawQ v 139+rawQ v 140*q v := by simp [dbank,bank181,bank,lower,early,base181,base137]
noncomputable def actual_u (base:Fin 364→ℚ)(v:Fin 364→ℤ):Port (Fin 364) ℚ :=
 actual_u_from_lower (dbank base v) (rawQ v) (q v) (b (v137 v)) (bU (v137 v))
noncomputable def actual_i (base:Fin 364→ℚ)(v:Fin 364→ℤ):Port (Fin 364) ℚ :=
 actual_i_from_lower (dbank base v) (rawQ v) (q v) (b (v137 v)) (bI (v137 v))
noncomputable def actual_startup_errors (base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,dbank base v i≠0) :=
 centered_fixed_errors (RingHom.id ℚ) (dbank base v) (rawQ v) hd (q v) (b (v137 v)) (bU (v137 v)) (bI (v137 v)) (exact137 base v) (exact139 base v)
 (eU (v137 v)) (eI (v137 v)) (bUlaw (v137 v)) (bIlaw (v137 v))
noncomputable def actual_abc (base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,dbank base v i≠0)(j:Fin 4) :=
 product_norm (base137 base v) v hd (actual_u base v) (actual_i base v) j
#print axioms actual_startup_errors
#print axioms actual_abc
end AtlasD6ActualStartupSession