import D6CleanActualFinalPoly
namespace AtlasD6Tag1Ungarded
open AtlasD6ActualFinalPoly AtlasD6ActualLatePoly AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6GenericGuard AtlasD6FinalNormalMap AtlasD6AllActualRoots AtlasD6ActualFourFold
open AtlasD6ActualFourFoldResidual AtlasD6ActualRoot228 AtlasD6Root215 AtlasD6ActualLateSimpleRoots D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6PhysicalActualELiteral
noncomputable section
def defect {A:Type*}[CommRing A](o:A×A×A×A×A):A:=4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6-o.1*o.2.2.2.2
lemma defect_map {A B:Type*}[CommRing A][CommRing B](f:A→+*B)(o:A×A×A×A×A):f (defect o)=defect (tupleMap f o):=by simp [defect,tupleMap,map_ofNat]
attribute [local irreducible] lateDD lateY lateE bankPoly physicalSameChartUpper tag1Clear tag1Normal
set_option maxRecDepth 4096 in
lemma guarded_actual {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1)
 (v:Fin 364→ℤ)(hd:∀j,d (fullBase (fun _=>1) v) v j≠0):
 defect (outQ v)=0 := by
 let B:=fullBase (fun _=>1) v
 have hdk:∀j,φ (d B v j)≠0:=fun j=>(map_ne_zero φ).2 (hd j)
 have hN:=res4 φ B v hdk u i w hu hi hw hw'
 have h215:=full215 (fun _=>1) v
 have hS:=fullSimple (fun _=>1) v
 have h228:=root228 (base215 (lateBase (fun _=>1) v) v) v
 -- direct one-fold terminal theorem uses current S4; avoids elaborating nested actual_clear proof type.
 have hY:=actual_tag1_fold_lower_residue φ (d B v) (AtlasD6ActualLowerSession.rawQ v) hdk (AtlasD6ActualLowerSession.q v) (stQ v).G (A0 B v).a (A0 B v).b (A0 B v).c h215 hS.1 h228 hS.2.1 hS.2.2.1 hS.2.2.2.1 (stQ v).H (stQ v).err hN
 let D:=lateDD (d B v) (AtlasD6ActualLowerSession.rawQ v) (AtlasD6ActualLowerSession.q v) (stQ v).G false
 let Y:=lateY (d B v) (AtlasD6ActualLowerSession.rawQ v) (AtlasD6ActualLowerSession.q v) (stQ v).G false (A0 B v).a (A0 B v).b (A0 B v).c
 let E:=lateE (d B v) (AtlasD6ActualLowerSession.rawQ v) (AtlasD6ActualLowerSession.q v) (stQ v).G false (A0 B v).a (A0 B v).b (A0 B v).c (stQ v).H (stQ v).err
 let hD:=lateDD_physical_spec φ (d B v) (AtlasD6ActualLowerSession.rawQ v) (AtlasD6ActualLowerSession.q v) (stQ v).G
 let P:=physicalSameChartUpper φ (d B v) (AtlasD6ActualLowerSession.rawQ v) hdk (AtlasD6ActualLowerSession.q v) D Y E hD.1 hD.2
 have hq:4*(outDirect (d B v) (AtlasD6ActualLowerSession.rawQ v) P).2.2.2.1^3-(outDirect (d B v) (AtlasD6ActualLowerSession.rawQ v) P).2.2.1^6+(outDirect (d B v) (AtlasD6ActualLowerSession.rawQ v) P).2.1^6=(outDirect (d B v) (AtlasD6ActualLowerSession.rawQ v) P).1*(outDirect (d B v) (AtlasD6ActualLowerSession.rawQ v) P).2.2.2.2 := (actualTag1_upper_clear_same_chart φ (RingHom.injective φ) (d B v) (AtlasD6ActualLowerSession.rawQ v) hdk (AtlasD6ActualLowerSession.q v) D Y E hD.1 hD.2 hS.2.2.2.2 hY).2
 have hP:P=upperQ v:=by unfold P upperQ;rw [upper_same]
 rw [hP] at hq
 unfold defect outQ
 exact sub_eq_zero.mpr hq
theorem defect_poly_zero {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1):
 defect outP=0 := by
 apply specialize
 intro v hd
 rw [defect_map,evalOut]
 exact guarded_actual φ u i w hu hi hw hw' v hd
theorem unguarded_all (K:Type*)[Field K][CharZero K](φ:ℚ→+*K)(u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1) (v:Fin 364→ℤ):
 4*(outQ v).2.2.2.1^3-(outQ v).2.2.1^6+(outQ v).2.1^6=(outQ v).1*(outQ v).2.2.2.2 :=by
 have h:=congrArg (ev v) (defect_poly_zero φ u i w hu hi hw hw')
 rw [defect_map,evalOut,map_zero] at h
 exact sub_eq_zero.mp h
#print axioms unguarded_all
end
end AtlasD6Tag1Ungarded

