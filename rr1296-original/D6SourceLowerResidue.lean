import D6SourceFourRes
import D6SourceClear
set_option linter.all false
set_option maxRecDepth 4096
namespace AtlasD6SourceCell
open AtlasD6SourceExactAudit AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6ActualStartupValues AtlasD6ActualFibreInputs AtlasD6ActualRoot228
open D6Tag1ActualUpperPorts D6FormalActualPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6LiteralAdjMV D6LiteralTapes D6Tag1ActualCRT AtlasD6WeightedUpper
variable {K:Type*}[Field K][CharZero K]
noncomputable def sourceLowerResidue (φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀j,φ (sourceD (sourceFullBase base v) v j)≠0)
 (u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1)(hq:φ (q v)≠0):=
 let B:=sourceFullBase base v
 let d:=sourceD B v
 let S:=sourceS4 B v
 let a:=sourceA0 B v
 actual_tag1_fold_lower_residue φ d (rawQ v) hd (q v) S.G a.a a.b a.c
 (by change d 215=rawQ v 215*(lead215 (sourceS4 B v).G).num+rawQ v 216*q v;rw [sourceS4G];exact sourceFull215 base v)
 (sourceFullSimple base v).1
 (by change d 228=rawQ v 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d (rawQ v) (q v) (sourceS4 B v).G))) (List.ofFn (projectionR d (sourceA0 B v).a (sourceA0 B v).b (sourceA0 B v).c))).1.num+rawQ v 229*q v;rw [sourceS4G,sourceA0_eq];exact sourceFull228 base v)
 (sourceFullSimple base v).2.1 (sourceFullSimple base v).2.2.1 (sourceFullSimple base v).2.2.2.1 S.H S.err
 (sourceRes4 φ B v hd u i w hu hi hw hw' hq)
#print axioms sourceLowerResidue
end AtlasD6SourceCell
