import D6CleanActualStartupLift
namespace AtlasD6ActualInitialResidual
open AtlasD6ActualStartupValues AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6StartupErrorPorts AtlasD6ActualStartupLift
open D6Tag1ActualUpperPorts D6FormalActualPorts
noncomputable def eUP (base:Fin 364→ℚ)(v:Fin 364→ℤ) :=
 euPort (dbank base v) (rawQ v) (q v) (b (v137 v)) (bU (v137 v)) (eU (v137 v))
noncomputable def eIP (base:Fin 364→ℚ)(v:Fin 364→ℤ) :=
 eiPort (dbank base v) (rawQ v) (q v) (b (v137 v)) (bI (v137 v)) (eI (v137 v))
noncomputable def abc (base:Fin 364→ℚ)(v:Fin 364→ℤ) :=
 realFourCoeffs (dbank base v) (rawQ v) (q v) (P v) (actual_u base v) (actual_i base v)
noncomputable def actualLift (base:Fin 364→ℚ)(v:Fin 364→ℤ) :=
 lift (dbank base v) (actual_u base v) (actual_i base v) (pConst (q v)) (eUP base v) (eIP base v) (abc base v).aa
noncomputable def actualInit (base:Fin 364→ℚ)(v:Fin 364→ℤ) :=
 initialPhysicalStage (dbank base v) (rawQ v) (q v) (b (v137 v)) (bU (v137 v)) (actualLift base v).1 (actualLift base v).2
noncomputable def actualErrors {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (dbank base v i)≠0) :=
 error_ports φ (dbank base v) (rawQ v) hd (q v) (b (v137 v)) (bU (v137 v)) (bI (v137 v))
 (eU (v137 v)) (eI (v137 v)) (exact137 base v) (exact139 base v) (bUlaw (v137 v)) (bIlaw (v137 v))
noncomputable def actualLift_read {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (dbank base v i)≠0) :=
 lift_read φ (dbank base v) hd (actual_u base v) (actual_i base v) (pConst (q v)) (eUP base v) (eIP base v) (abc base v).aa
 (actualErrors φ base v hd).1 (actualErrors φ base v hd).2
noncomputable def residual_actual {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (dbank base v i)≠0)
 (u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1) := by
 have he:=actualErrors φ base v hd
 have hl:=actualLift_read φ base v hd
 exact initialStage_same_raw_residual φ (dbank base v) (rawQ v) hd (q v) (b (v137 v)) (bU (v137 v)) (bI (v137 v)) (P v)
  (actualLift base v).1 (actualLift base v).2 (value φ (dbank base v) (eUP base v)) (value φ (dbank base v) (eIP base v)) u i w
  (by simpa only [value_const,eUP] using he.1) (by simpa only [value_const,eIP] using he.2) hu hi hw hw' hl.1 (by simpa only [value_const,actualLift,abc,actual_u,actual_i,Function.comp_def] using hl.2)
#print axioms residual_actual
end AtlasD6ActualInitialResidual