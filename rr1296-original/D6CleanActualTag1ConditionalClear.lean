import D6CleanActualFourFoldResidual
namespace AtlasD6ActualTag1ConditionalClear
open AtlasD6ActualFourFold AtlasD6ActualFourFoldResidual AtlasD6ActualLowerSession
open D6PhysicalActualELiteral D6Tag1ActualUpperPorts D6FormalActualPorts D6Tag1ProjectionClosure D6Tag1ActualCRT D6Tag1PhysicalOrchestration D6LiteralAdjMV D6LiteralTapes
noncomputable def final_clear {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,φ (d base v i)≠0)
 (u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1)
 (h215:d base v 215=rawQ v 215*(lead215 (S4 base v).G).num+rawQ v 216*q v)
 (h217:d base v 217=rawQ v 217+rawQ v 218*q v)
 (h228:d base v 228=rawQ v 228*(actualSupportD (d base v) 8 (padded (List.ofFn (D0Tape (d base v) (rawQ v) (q v) (S4 base v).G))) (List.ofFn (projectionR (d base v) (A0 base v).a (A0 base v).b (A0 base v).c))).1.num+rawQ v 229*q v)
 (h230:d base v 230=rawQ v 230+rawQ v 231*q v)
 (h241:d base v 241=rawQ v 241+rawQ v 242*q v)
 (h252:d base v 252=rawQ v 252+rawQ v 253*q v)
 (h274:d base v 274=ctrEta (rawQ v)+ctrXi (rawQ v)*q v) :=
 actual_tag1_fold_materialized_to_clear φ (RingHom.injective φ) (d base v) (rawQ v) hd (q v) (A0 base v).a (A0 base v).b (A0 base v).c
 (S0 base v) (f0 base v) (f1 base v) (f2 base v) (f3 base v)
 (res0 φ base v hd u i w hu hi hw hw') (spec0 φ base v hd) (spec1 φ base v hd) (spec2 φ base v hd) (spec3 φ base v hd)
 h215 h217 h228 h230 h241 h252 h274
#print axioms final_clear
end AtlasD6ActualTag1ConditionalClear