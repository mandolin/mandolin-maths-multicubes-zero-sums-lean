import D6SourceFullRoots
import D6Tag1ActualStartupNormJoin
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6ActualFibreInputs AtlasD6ActualInitialResidual AtlasD6ActualG4Locality AtlasD6ActualRoot228 AtlasD6ActualLowerProduct AtlasD6ActualStartupValues AtlasD6StartupErrorPorts AtlasD6ActualFourFold
open D6Tag1ActualUpperPorts D6FormalActualPorts D6PhysicalH0Exact D6Tag1PhysicalOrchestration D6PhysicalQuotient D6LiteralTapes D6Tag1ActualCRT D6PhysicalActualELiteral D6ActualVmat D6ActualProjectedTagOne D6Tag1ActualBasisPort
local notation "PT" => Port (Fin 364) ℚ
noncomputable def sourceB (base:Fin 364→ℚ)(v:Fin 364→ℤ):=sourceBaseAllSupport base v
noncomputable def sourceA0 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=abc (sourceB base v) v
noncomputable def sourceS0 (base:Fin 364→ℚ)(v:Fin 364→ℤ):= 
 sourceStartupStage (sourceD base v) (.localized (actual_u (sourceB base v) v)) (.localized (actual_i (sourceB base v) v)) (.plain (q v))
 (.localized (eUP (sourceB base v) v)) (.localized (eIP (sourceB base v) v)) (sourceA0 base v).aa
noncomputable def sourceF0 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=fibre (sourceB base v) v 0
noncomputable def sourceF1 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=fibre (sourceB base v) v 1
noncomputable def sourceF2 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=fibre (sourceB base v) v 2
noncomputable def sourceF3 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=fibre (sourceB base v) v 3
noncomputable def sourceS1 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=
 physicalFibreStep (sourceD base v) (rawQ v) 0 (sourceS0 base v) (sourceA0 base v).a (sourceA0 base v).b (sourceA0 base v).c (sourceF0 base v)
noncomputable def sourceS2 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=
 physicalFibreStep (sourceD base v) (rawQ v) 1 (sourceS1 base v) (sourceA0 base v).a (sourceA0 base v).b (sourceA0 base v).c (sourceF1 base v)
noncomputable def sourceS3 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=
 physicalFibreStep (sourceD base v) (rawQ v) 2 (sourceS2 base v) (sourceA0 base v).a (sourceA0 base v).b (sourceA0 base v).c (sourceF2 base v)
noncomputable def sourceS4 (base:Fin 364→ℚ)(v:Fin 364→ℤ):=
 physicalFibreStep (sourceD base v) (rawQ v) 3 (sourceS3 base v) (sourceA0 base v).a (sourceA0 base v).b (sourceA0 base v).c (sourceF3 base v)
lemma sourceS0H (base:Fin 364→ℚ)(v:Fin 364→ℤ):(sourceS0 base v).H=sourceH0v v (sourceD base v):=by
 unfold sourceS0 sourceStartupStage sourceH0v actual_u actual_i eUP eIP sourceB sourceD
 rfl
lemma sourceS1H (base:Fin 364→ℚ)(v:Fin 364→ℤ):(sourceS1 base v).H=sourceH1v v (sourceD base v):=by
 unfold sourceS1;rw [step_H,sourceS0H];rfl
lemma sourceS2H (base:Fin 364→ℚ)(v:Fin 364→ℤ):(sourceS2 base v).H=sourceH2v v (sourceD base v):=by
 unfold sourceS2;rw [step_H,sourceS1H];rfl
lemma sourceS3H (base:Fin 364→ℚ)(v:Fin 364→ℤ):(sourceS3 base v).H=sourceH3v v (sourceD base v):=by
 unfold sourceS3;rw [step_H,sourceS2H];rfl
lemma sourceS0G (base:Fin 364→ℚ)(v:Fin 364→ℤ):(sourceS0 base v).G=sourceG0v v (sourceD base v):=rfl
lemma sourceS1G (base:Fin 364→ℚ)(v:Fin 364→ℤ):(sourceS1 base v).G=sourceG1v v (sourceD base v):=by
 unfold sourceS1;rw [step_G,sourceS0G];rfl
lemma sourceS2G (base:Fin 364→ℚ)(v:Fin 364→ℤ):(sourceS2 base v).G=sourceG2v v (sourceD base v):=by
 unfold sourceS2;rw [step_G,sourceS1G];rfl
lemma sourceS3G (base:Fin 364→ℚ)(v:Fin 364→ℤ):(sourceS3 base v).G=sourceG3v v (sourceD base v):=by
 unfold sourceS3;rw [step_G,sourceS2G];rfl
lemma sourceS4G (base:Fin 364→ℚ)(v:Fin 364→ℤ):(sourceS4 base v).G=sourceG4v v (sourceD base v):=by
 unfold sourceS4;rw [step_G,sourceS3G];rfl
lemma sourceA0_eq (base:Fin 364→ℚ)(v:Fin 364→ℤ):sourceA0 base v=AA v (sourceD base v):=rfl
noncomputable def sourceSpec0 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀j,φ (sourceD base v j)≠0):=
 actual_fibre_specs φ (sourceB base v) v hd 0 (sourceS0 base v).H (by rw [sourceS0H];exact sourceAllSupport_roots_actual base v 0)
noncomputable def sourceSpec1 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀j,φ (sourceD base v j)≠0):=
 actual_fibre_specs φ (sourceB base v) v hd 1 (sourceS1 base v).H (by rw [sourceS1H];exact sourceAllSupport_roots_actual base v 1)
noncomputable def sourceSpec2 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀j,φ (sourceD base v j)≠0):=
 actual_fibre_specs φ (sourceB base v) v hd 2 (sourceS2 base v).H (by rw [sourceS2H];exact sourceAllSupport_roots_actual base v 2)
noncomputable def sourceSpec3 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀j,φ (sourceD base v j)≠0):=
 actual_fibre_specs φ (sourceB base v) v hd 3 (sourceS3 base v).H (by rw [sourceS3H];exact sourceAllSupport_roots_actual base v 3)
#print axioms sourceS4G
#print axioms sourceSpec3
end AtlasD6SourceCell
