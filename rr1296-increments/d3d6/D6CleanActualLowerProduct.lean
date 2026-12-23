import D6CleanActualLowerSession
namespace AtlasD6ActualLowerProduct
open AtlasD6ActualLowerSession D6Tag1ActualUpperPorts D6FormalActualPorts AtlasD6ActualLowerBank
noncomputable def base181 (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ :=
 fun i=>if i=181 then rawQ v 181+rawQ v 182*q v else base i
noncomputable def bank181 (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ := bank (base181 base v) v
lemma exact181 (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 bank181 base v 181=rawQ v 181+rawQ v 182*q v := by
 simp [bank181,bank,lower,early,base181]
noncomputable def point_norm (base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,bank181 base v i≠0)(j:Fin 4) :=
 fourStage_regular_norm (RingHom.id ℚ) (bank181 base v) (rawQ v) hd (q v) (P v) (actual_session (base181 base v) v) j
noncomputable def product_norm (base:Fin 364→ℚ)(v:Fin 364→ℤ)(hd:∀i,bank181 base v i≠0)(u i:Port (Fin 364) ℚ)(j:Fin 4) :=
 realFourCoeffs_product (RingHom.id ℚ) (bank181 base v) (rawQ v) hd (q v) (P v) u i (actual_session (base181 base v) v) (exact181 base v) j
#print axioms exact181
#print axioms point_norm
#print axioms product_norm
end AtlasD6ActualLowerProduct