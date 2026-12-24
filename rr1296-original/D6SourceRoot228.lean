import D6SourceRoot215
import D6CleanActualRoot228
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6FourDLocality AtlasD6ActualRoot228 AtlasD6ActualStartupSession AtlasD6ActualLowerProduct AtlasD6ActualLowerSession AtlasD6ActualLowerBank AtlasD6FirstSupportRoot AtlasD6SupportLocality AtlasD6PrimitiveLocality AtlasD6FoldHLocality
open D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6LiteralAdjMV D6PhysicalH0Exact D6Tag1ActualUpperPorts
local notation "PT" => Port (Fin 364) ℚ
lemma sourceD0_local (v:Fin 364→ℤ)(k:Fin 10):
 Local Before228 (fun d=>D0Tape d (rawQ v) (q v) (sourceG4v v d) k):=by
 have hv:Local Before228 (fun d=>(lowerLeadInv d (rawQ v) (sourceLead215 v d)).1):=
   (inverse_local 215 (Or.inr (Or.inl rfl):Before228 215) (rawQ v 215) (rawQ v 216) _ (widen (sourceLead215_local v))).1
 have ha:=mul_local (const_local Before228 6) hv
 unfold D0Tape monic9Tape
 split
 · exact (center_local 217 (Or.inr (Or.inr rfl):Before228 217) (q v) (rawQ v 217) (rawQ v 218) _
      _ (mul_local (widen (sourceG4v_local v _)) ha)).1
 · exact const_local Before228 1
noncomputable def sourceProj228 (v:Fin 364→ℤ)(d:Fin 364→ℚ):PT:=
 (actualSupportD d 8 (padded (List.ofFn (D0Tape d (rawQ v) (q v) (sourceG4v v d))))
   (List.ofFn (projectionR d (AA v d).a (AA v d).b (AA v d).c))).1
lemma sourceProj228_local (v:Fin 364→ℤ):Local Before228 (sourceProj228 v):=
 support_det_local 8 _ _ (padded_local _ (sourceD0_local v)) (projection_local v)
noncomputable def sourceBase228 (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ:=
 fun i=>if i=228 then rawQ v 228*(sourceProj228 v (sourceD base v)).num+rawQ v 229*q v else base i
lemma sourceBase228_early (base:Fin 364→ℚ)(v:Fin 364→ℤ):Agree Early (sourceBase228 base v) base:=by
 intro i hi;unfold sourceBase228
 split_ifs with h
 · subst i;exfalso;exact (by decide:¬(228:Nat)<207) hi
 · rfl
lemma sourceD228_agree (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 Agree Before228 (sourceD (sourceBase228 base v) v) (sourceD base v):=by
 intro i hi
 rcases hi with h|h|h
 · exact sourceD_early_agree _ _ v (sourceBase228_early base v) i h
 · subst i;simp [sourceD,dbank,bank181,AtlasD6ActualLowerSession.bank,lower,early,base181,base137,sourceBaseAllSupport,sourceBase228]
 · subst i;simp [sourceD,dbank,bank181,AtlasD6ActualLowerSession.bank,lower,early,base181,base137,sourceBaseAllSupport,sourceBase228]
theorem sourceRoot228 (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 sourceD (sourceBase228 base v) v 228=rawQ v 228*(sourceProj228 v (sourceD (sourceBase228 base v) v)).num+rawQ v 229*q v:=by
 rw [(sourceProj228_local v).2 _ _ (sourceD228_agree base v)]
 simp [sourceD,dbank,bank181,AtlasD6ActualLowerSession.bank,lower,early,base181,base137,sourceBaseAllSupport,sourceBase228]
#print axioms sourceRoot228
end AtlasD6SourceCell
