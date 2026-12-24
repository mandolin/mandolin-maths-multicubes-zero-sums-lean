import D6CleanActualRoot228
namespace AtlasD6AllActualRoots
open AtlasD6PortLocality AtlasD6FourDLocality AtlasD6ActualG4Locality AtlasD6Root215 AtlasD6ActualRoot228 AtlasD6ActualFourFold AtlasD6AllSupportRoots AtlasD6FirstSupportRoot AtlasD6ActualStartupSession AtlasD6ActualLowerProduct AtlasD6ActualLowerSession AtlasD6ActualLowerBank AtlasD6ActualLateSimpleRoots AtlasD6ActualTag1ConditionalClear
open D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualCRT
noncomputable def fullBase (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ :=
 base228 (base215 (lateBase base v) v) v
lemma full215 (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 d (fullBase base v) v 215=rawQ v 215*(lead215 (S4 (fullBase base v) v).G).num+rawQ v 216*q v := by
 let b:=base215 (lateBase base v) v
 have he:=d228_agree b v
 have hh:=root215 (lateBase base v) v
 rw [S4G] at hh ⊢
 change d (base228 b v) v 215=rawQ v 215*(lead v (d (base228 b v) v)).num+rawQ v 216*q v
 rw [he 215 (Or.inr (Or.inl rfl)),(lead_local v).2 _ _ (d_early_agree _ _ v (base228_early b v))]
 exact hh
lemma fullSimple (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 d (fullBase base v) v 217=rawQ v 217+rawQ v 218*q v ∧
 d (fullBase base v) v 230=rawQ v 230+rawQ v 231*q v ∧
 d (fullBase base v) v 241=rawQ v 241+rawQ v 242*q v ∧
 d (fullBase base v) v 252=rawQ v 252+rawQ v 253*q v ∧
 d (fullBase base v) v 274=ctrEta (rawQ v)+ctrXi (rawQ v)*q v := by
 simp [fullBase,d,B,dbank,bank181,AtlasD6ActualLowerSession.bank,lower,early,base181,base137,baseAllSupport,base215,base228,lateBase]
noncomputable def actual_clear {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(base:Fin 364→ℚ)(v:Fin 364→ℤ)
 (hd:∀i,φ (d (fullBase base v) v i)≠0)(u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1) :=
 final_clear φ (fullBase base v) v hd u i w hu hi hw hw'
 (full215 base v) (fullSimple base v).1 (root228 (base215 (lateBase base v) v) v)
 (fullSimple base v).2.1 (fullSimple base v).2.2.1 (fullSimple base v).2.2.2.1 (fullSimple base v).2.2.2.2
#print axioms actual_clear
end AtlasD6AllActualRoots