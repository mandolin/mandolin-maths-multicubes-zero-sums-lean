import D6SourceRoot228
import D6CleanAllActualRoots
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6FourDLocality AtlasD6ActualRoot228 AtlasD6FirstSupportRoot AtlasD6ActualStartupSession AtlasD6ActualLowerProduct AtlasD6ActualLowerSession AtlasD6ActualLowerBank AtlasD6ActualLateSimpleRoots
open D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualCRT
noncomputable def sourceFullBase (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ:=
 sourceBase228 (sourceBase215 (lateBase base v) v) v
lemma sourceFull215 (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 sourceD (sourceFullBase base v) v 215=rawQ v 215*(sourceLead215 v (sourceD (sourceFullBase base v) v)).num+rawQ v 216*q v:=by
 let b:=sourceBase215 (lateBase base v) v
 have he:=sourceD228_agree b v
 have hh:=sourceRoot215 (lateBase base v) v
 change sourceD (sourceBase228 b v) v 215=rawQ v 215*(sourceLead215 v (sourceD (sourceBase228 b v) v)).num+rawQ v 216*q v
 rw [he 215 (Or.inr (Or.inl rfl)),(sourceLead215_local v).2 _ _ (sourceD_early_agree _ _ v (sourceBase228_early b v))]
 exact hh
lemma sourceFullSimple (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 sourceD (sourceFullBase base v) v 217=rawQ v 217+rawQ v 218*q v ∧
 sourceD (sourceFullBase base v) v 230=rawQ v 230+rawQ v 231*q v ∧
 sourceD (sourceFullBase base v) v 241=rawQ v 241+rawQ v 242*q v ∧
 sourceD (sourceFullBase base v) v 252=rawQ v 252+rawQ v 253*q v ∧
 sourceD (sourceFullBase base v) v 274=ctrEta (rawQ v)+ctrXi (rawQ v)*q v:=by
 simp [sourceFullBase,sourceD,dbank,bank181,AtlasD6ActualLowerSession.bank,lower,early,base181,base137,sourceBaseAllSupport,sourceBase215,sourceBase228,lateBase]
theorem sourceFull228 (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 sourceD (sourceFullBase base v) v 228=rawQ v 228*(sourceProj228 v (sourceD (sourceFullBase base v) v)).num+rawQ v 229*q v:=
 sourceRoot228 (sourceBase215 (lateBase base v) v) v
theorem sourceFullSupport (base:Fin 364→ℚ)(v:Fin 364→ℤ)(j:Fin 4):
 sourceD (sourceFullBase base v) v (supportRead j)=rawQ v (supportRead j)*(sourceSupport v j (sourceD (sourceFullBase base v) v)).num+rawQ v (supportReadNext j)*q v:=
 sourceAllSupport_roots_actual (sourceFullBase base v) v j
#print axioms sourceFull215
#print axioms sourceFullSimple
#print axioms sourceFull228
#print axioms sourceFullSupport
end AtlasD6SourceCell
