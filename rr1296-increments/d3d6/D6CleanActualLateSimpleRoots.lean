import D6CleanActualTag1ConditionalClear
namespace AtlasD6ActualLateSimpleRoots
open AtlasD6ActualFourFold AtlasD6AllSupportRoots AtlasD6ActualStartupSession AtlasD6ActualLowerProduct AtlasD6ActualLowerSession AtlasD6ActualLowerBank D6Tag1ActualCRT
noncomputable def lateBase (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ :=
 fun i=>if i=217 then rawQ v 217+rawQ v 218*q v else
 if i=230 then rawQ v 230+rawQ v 231*q v else
 if i=241 then rawQ v 241+rawQ v 242*q v else
 if i=252 then rawQ v 252+rawQ v 253*q v else
 if i=274 then ctrEta (rawQ v)+ctrXi (rawQ v)*q v else base i
noncomputable def dlate (base:Fin 364→ℚ)(v:Fin 364→ℤ):=d (lateBase base v) v
theorem late_simple (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 dlate base v 217=rawQ v 217+rawQ v 218*q v ∧
 dlate base v 230=rawQ v 230+rawQ v 231*q v ∧
 dlate base v 241=rawQ v 241+rawQ v 242*q v ∧
 dlate base v 252=rawQ v 252+rawQ v 253*q v ∧
 dlate base v 274=ctrEta (rawQ v)+ctrXi (rawQ v)*q v := by
 simp [dlate,d,B,dbank,bank181,AtlasD6ActualLowerSession.bank,lower,early,base181,base137,baseAllSupport,lateBase]
#print axioms late_simple
end AtlasD6ActualLateSimpleRoots