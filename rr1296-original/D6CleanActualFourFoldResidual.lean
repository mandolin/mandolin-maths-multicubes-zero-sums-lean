import D6CleanActualFourFold
namespace AtlasD6ActualFourFoldResidual
open AtlasD6ActualFourFold AtlasD6ActualInitialResidual AtlasD6ActualLowerSession D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6FormalActualPorts
noncomputable def legal0 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (d base v i)≠0) :=
 fibreInputSpecs_legal φ (d base v) (rawQ v) hd (q v) 0 (S0 base v) (A0 base v).a (A0 base v).b (A0 base v).c (f0 base v) (spec0 φ base v hd)
noncomputable def legal1 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (d base v i)≠0) :=
 fibreInputSpecs_legal φ (d base v) (rawQ v) hd (q v) 1 (S1 base v) (A0 base v).a (A0 base v).b (A0 base v).c (f1 base v) (spec1 φ base v hd)
noncomputable def legal2 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (d base v i)≠0) :=
 fibreInputSpecs_legal φ (d base v) (rawQ v) hd (q v) 2 (S2 base v) (A0 base v).a (A0 base v).b (A0 base v).c (f2 base v) (spec2 φ base v hd)
noncomputable def legal3 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (d base v i)≠0) :=
 fibreInputSpecs_legal φ (d base v) (rawQ v) hd (q v) 3 (S3 base v) (A0 base v).a (A0 base v).b (A0 base v).c (f3 base v) (spec3 φ base v hd)
noncomputable def res0 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (d base v i)≠0)
 (u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1) :=
 residual_actual φ (B base v) v hd u i w hu hi hw hw'
noncomputable def res1 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (d base v i)≠0)
 (u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1) :=
 useFibre_preserves φ (d base v) hd (q v) _ (S0 base v) _ (res0 φ base v hd u i w hu hi hw hw') (legal0 φ base v hd)
noncomputable def res2 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (d base v i)≠0)
 (u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1) :=
 useFibre_preserves φ (d base v) hd (q v) _ (S1 base v) _ (res1 φ base v hd u i w hu hi hw hw') (legal1 φ base v hd)
noncomputable def res3 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (d base v i)≠0)
 (u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1) :=
 useFibre_preserves φ (d base v) hd (q v) _ (S2 base v) _ (res2 φ base v hd u i w hu hi hw hw') (legal2 φ base v hd)
noncomputable def res4 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (d base v i)≠0)
 (u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1) :=
 useFibre_preserves φ (d base v) hd (q v) _ (S3 base v) _ (res3 φ base v hd u i w hu hi hw hw') (legal3 φ base v hd)
#print axioms res4
end AtlasD6ActualFourFoldResidual