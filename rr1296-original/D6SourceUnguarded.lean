import D6SourceFinalPoly
import D6CleanTag1Unguarded
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6SourceExactAudit AtlasD6Tag1Ungarded AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasD6ActualFinalPoly AtlasD6WeightedUpper AtlasD6PhaseUpper
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6PhysicalActualELiteral
noncomputable section
attribute [local irreducible] lateDD lateY lateE bankPoly sourcePhysicalSameChartUpper sourceUpperDirect tag1Clear tag1Normal
theorem sourceGuarded_actual {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1)
 (v:Fin 364→ℤ)(hq:q v≠0)(hd:∀j,sourceD (sourceFullBase (fun _=>1) v) v j≠0):
 defect (sourceOutQ v)=0 :=by
 let B:=sourceFullBase (fun _=>1) v
 let d:=sourceD B v
 let a:=sourceA0 B v
 have hdk:∀j,φ (d j)≠0:=fun j=>(map_ne_zero φ).2 (hd j)
 have hY:=sourceLowerResidue φ (fun _=>1) v hdk u i w hu hi hw hw' ((map_ne_zero φ).2 hq)
 let D:=lateDD d (rawQ v) (q v) (sourceStQ v).G false
 let Y:=lateY d (rawQ v) (q v) (sourceStQ v).G false a.a a.b a.c
 let E:=lateE d (rawQ v) (q v) (sourceStQ v).G false a.a a.b a.c (sourceStQ v).H (sourceStQ v).err
 let hD:=lateDD_physical_spec φ d (rawQ v) (q v) (sourceStQ v).G
 let P:=sourcePhysicalSameChartUpper false false 0 φ d (rawQ v) hdk (q v) D Y E hD.1 hD.2
 have hb:=weighted_certified_same_bank_upper (1:K) 0 (by simp) φ d (rawQ v) hdk (q v)
   (1:K) (by simp) (bankPoly φ d D) (bankPoly φ d Y) (bankPoly φ d E) hD.1 hD.2 (sourceFullSimple (fun _=>1) v).2.2.2.2 hY
 have hr:=sourcePhysicalSameChartUpper_reads false false 0 φ d (rawQ v) hdk (q v) D Y E hD.1 hD.2
 have hh:4*(readPhysicalUpper φ d P).Z^3-(readPhysicalUpper φ d P).S^6+(readPhysicalUpper φ d P).H^6=(readPhysicalUpper φ d P).N*(readPhysicalUpper φ d P).E:=by
   dsimp only [P]
   rw [hr]
   simpa [intPhase] using hb
 have hq':4*(outDirect d (rawQ v) P).2.2.2.1^3-(outDirect d (rawQ v) P).2.2.1^6+(outDirect d (rawQ v) P).2.1^6=(outDirect d (rawQ v) P).1*(outDirect d (rawQ v) P).2.2.2.2 := (sameTag1ClearNormal φ (RingHom.injective φ) d (rawQ v) hdk (readUnaltered P.N) (readUnaltered P.H) (readUnaltered P.S) (readUnaltered P.Z) (readUnaltered P.E) hh).2
 have hP:P=sourceUpperQ v:=by
   unfold P sourceUpperQ
   rw [sourceUpper_same]
 rw [hP] at hq'
 unfold defect sourceOutQ
 exact sub_eq_zero.mpr hq'
theorem sourceDefect_poly_zero {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1):
 defect sourceOutP=0:=by
 apply sourceSpecialize
 intro v hq hd
 rw [defect_map,evalSourceOut]
 exact sourceGuarded_actual φ u i w hu hi hw hw' v hq hd
theorem sourceUnguarded_all (K:Type*)[Field K][CharZero K](φ:ℚ→+*K)(u i w:K)(hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw':w≠1)(v:Fin 364→ℤ):
 4*(sourceOutQ v).2.2.2.1^3-(sourceOutQ v).2.2.1^6+(sourceOutQ v).2.1^6=(sourceOutQ v).1*(sourceOutQ v).2.2.2.2:=by
 have h:=congrArg (ev v) (sourceDefect_poly_zero φ u i w hu hi hw hw')
 rw [defect_map,evalSourceOut,map_zero] at h
 exact sub_eq_zero.mp h
#print axioms sourceUnguarded_all
end
end AtlasD6SourceCell
