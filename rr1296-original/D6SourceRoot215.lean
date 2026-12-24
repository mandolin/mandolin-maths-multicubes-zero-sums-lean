import D6SourceG4Local
import D6CleanActualRoot215
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6FourDLocality AtlasD6ActualStartupSession AtlasD6ActualLowerProduct AtlasD6ActualLowerSession AtlasD6ActualLowerBank AtlasD6FirstSupportRoot
open D6FormalActualPorts D6PhysicalActualELiteral
noncomputable def sourceD (base:Fin 364→ℚ)(v:Fin 364→ℤ):=dbank (sourceBaseAllSupport base v) v
noncomputable def sourceLead215 (v:Fin 364→ℤ)(d:Fin 364→ℚ):Port (Fin 364) ℚ:=lead215 (sourceG4v v d)
lemma sourceLead215_local (v:Fin 364→ℤ):Local Early (sourceLead215 v):=
 mul_local (const_local Early 6) (sourceG4v_local v 9)
noncomputable def sourceBase215 (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ :=
 fun i=>if i=215 then rawQ v 215*(sourceLead215 v (sourceD base v)).num+rawQ v 216*q v else base i
lemma sourceBase215_early (base:Fin 364→ℚ)(v:Fin 364→ℤ):Agree Early (sourceBase215 base v) base:=by
 intro i hi
 unfold sourceBase215
 split_ifs with h
 · subst i;exfalso;exact (by decide:¬(215:Nat)<207) hi
 · rfl
theorem sourceD_early_agree (base base':Fin 364→ℚ)(v:Fin 364→ℤ)(h:Agree Early base base'):
 Agree Early (sourceD base v) (sourceD base' v):=by
 apply dbank_agree
 intro i hi
 exact (sourceBaseAll_early base v i hi).trans ((h i hi).trans (sourceBaseAll_early base' v i hi).symm)
theorem sourceRoot215 (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 sourceD (sourceBase215 base v) v 215=rawQ v 215*(sourceLead215 v (sourceD (sourceBase215 base v) v)).num+rawQ v 216*q v:=by
 rw [(sourceLead215_local v).2 _ _ (sourceD_early_agree _ _ v (sourceBase215_early base v))]
 simp [sourceD,dbank,bank181,AtlasD6ActualLowerSession.bank,lower,early,base181,base137,sourceBaseAllSupport,sourceBase215]
#print axioms sourceRoot215
end AtlasD6SourceCell
