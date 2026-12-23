import D6CleanActualG4Locality
namespace AtlasD6Root215
open AtlasD6PortLocality AtlasD6FourDLocality AtlasD6ActualG4Locality AtlasD6ActualFourFold AtlasD6AllSupportRoots AtlasD6FirstSupportRoot AtlasD6ActualStartupSession AtlasD6ActualLowerProduct AtlasD6ActualLowerSession AtlasD6ActualLowerBank
open D6FormalActualPorts D6PhysicalActualELiteral
noncomputable def lead (v:Fin 364→ℤ)(d:Fin 364→ℚ):Port (Fin 364) ℚ:=lead215 (G4 v d)
lemma lead_local (v:Fin 364→ℤ):Local Early (lead v) :=
 mul_local (const_local Early 6) (G4_local v 9)
noncomputable def base215 (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ :=
 fun i=>if i=215 then rawQ v 215*(lead v (d base v)).num+rawQ v 216*q v else base i
lemma base215_early (base:Fin 364→ℚ)(v:Fin 364→ℤ):Agree Early (base215 base v) base := by
 intro i hi
 unfold base215
 split_ifs with h
 · subst i;exfalso;exact (by decide:¬(215:Nat)<207) hi
 · rfl
theorem d_early_agree (base base':Fin 364→ℚ)(v:Fin 364→ℤ)(h:Agree Early base base'):
 Agree Early (d base v) (d base' v) := by
 apply dbank_agree
 intro i hi
 exact (baseAll_early base v i hi).trans ((h i hi).trans (baseAll_early base' v i hi).symm)
theorem root215 (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 d (base215 base v) v 215=rawQ v 215*(lead215 (S4 (base215 base v) v).G).num+rawQ v 216*q v := by
 rw [S4G]
 change d (base215 base v) v 215=rawQ v 215*(lead v (d (base215 base v) v)).num+rawQ v 216*q v
 rw [(lead_local v).2 _ _ (d_early_agree _ _ v (base215_early base v))]
 simp [d,B,dbank,bank181,AtlasD6ActualLowerSession.bank,lower,early,base181,base137,baseAllSupport,base215]
#print axioms root215
end AtlasD6Root215