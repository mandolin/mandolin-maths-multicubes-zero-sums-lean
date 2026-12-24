import RR1296D4B2ActualProjRawLocality
import RR1296D4B2ActualFullBankNeutral
import RR1296D4B2ActualDpFullRawLocality
import RR1296D4B2ActualLateInversePatch
namespace RR1296D4B2ActualStartProjNeutral
open D6FormalActualPorts D6PhysicalActualELiteral AtlasD6UniversalStart AtlasD6UniversalBank RR1296D4B2ActualG4RawLocality RR1296D4B2ActualProjRawLocality RR1296D4B2ActualDpFullRawLocality RR1296D4B2ActualLateInversePatch RR1296D4B2ActualLateCenterPatch
set_option maxHeartbeats 1500000
lemma actual_start_proj_neutral (s:Start ℤ)(q:ℕ)[Fact q.Prime](hq:s.q=q)(hDp:dpFull s (fun _=>1)=fun _=>1)
 (h215:s.raw 215*(lead215 (g4 s (fun _=>1))).num+s.raw 216*s.q=1)(h217:s.raw 217+s.raw 218*s.q=1)
 (hproj:((proj s (fun _=>1)).num:ZMod q)≠0):
 ∃w:Fin 364→ℤ,(∀k,k.val<228→w k=s.raw k) ∧ dpFull {s with raw:=w} (fun _=>1)=(fun _=>1)∧
 w 215*(lead215 (g4 {s with raw:=w} (fun _=>1))).num+w 216*s.q=1∧w 217+w 218*s.q=1∧
 w 228*(proj {s with raw:=w} (fun _=>1)).num+w 229*s.q=1∧w 230+w 231*s.q=1:=by
 obtain ⟨v,hv,hv1⟩:=actual228_inverse_patch s.raw q (proj s (fun _=>1)) hproj
 let w:=patchCenter v 230 (fun _=>0)
 have HW(k:Fin 364)(hk:k.val<230):w k=v k:=patch_center_low v 230 (fun _=>0) k hk
 have HP(k:Fin 364)(hk:k.val<228):w k=s.raw k:=(HW k (by omega)).trans (hv k hk)
 have HG:=g4_agree207 s w (fun _=>1) (fun k hk=>HP k (by omega))
 have HB:=dpFull_agree215 s w (fun _=>1) (fun k hk=>HP k (by omega))
 have HJ:=proj_agree228 s w (fun _=>1) HP
 have Ha:w 230=1:=patch_center_eta v 230 (by decide) (fun _=>0)
 have Hb:w 231=0:=patch_center_xi v 230 (by decide) (fun _=>0)
 refine ⟨w,HP,HB.trans hDp,?_,?_,?_,?_⟩
 · rw [HP 215 (by decide),HP 216 (by decide),HG];exact h215
 · rw [HP 217 (by decide),HP 218 (by decide)];exact h217
 · rw [HW 228 (by decide),HW 229 (by decide),HJ]
   exact (congrArg (fun Q:ℤ=>v 228*(proj s (fun _=>1)).num+v 229*Q=1) hq).mpr hv1
 · rw [Ha,Hb,zero_mul,add_zero]
#print axioms actual_start_proj_neutral
end RR1296D4B2ActualStartProjNeutral
