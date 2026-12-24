import D6SourceSevenGammaLocalRawEval
import D6SourceSevenGammaLocalPortBinding
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial AtlasD6SevenInterface
noncomputable local instance sgStripCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
theorem sgLocalRow8_other (tag:Fin 16)(pos:Bool)(i:Fin 7)(h1:i≠1)(h6:i≠6):
 sgLocalRow8 tag pos i=splitPolyRow (sgLocalMask i) (sgLocalBase8 tag pos i) (sgLocalShift8 tag pos i):=by
 simp only [sgLocalRow8,if_neg h1,if_neg h6]
theorem sgLocalRow8_N (tag:Fin 16)(pos:Bool):
 sgLocalRow8 tag pos 1=NrowWeighted sgNMask (sgTail 57) (sgTail 58) (sgTail 59) (sgTail 60) (sgTail 61) (sgTail 62) (sgTail 63) (sgTail 64) (sgTail 65) (sgTail 68) (sgTail 69) (sgLocalShift8 tag pos 1):=by
 simp only [sgLocalRow8,if_pos rfl,if_true,sgLocalMask_N]
theorem sgLocalFs_B (tag:Fin 16)(pos:Bool):
 sgLocalFs tag pos 0=correctedFace (sgLocalMask 0) sgE17B.1 sgBAlter 4 (splitPolyRow (sgLocalMask 0) sgRowB (sgLocalShift8 tag pos 0)):=by
 simp only [sgLocalFs,if_pos rfl,if_true,sgLocalRow8_other tag pos 0 (by decide) (by decide),sgLocalBase8_B,sgE17B_mod]
theorem sgLocalFs_V (tag:Fin 16)(pos:Bool):
 sgLocalFs tag pos 2=correctedFace (sgLocalMask 2) sgE17D.1 sgVAlter 1 (splitPolyRow (sgLocalMask 2) sgRowV (sgLocalShift8 tag pos 2)):=by
 simp only [sgLocalFs,if_neg (show (2:Fin 7)≠0 by decide),if_pos rfl,if_true,sgLocalRow8_other tag pos 2 (by decide) (by decide),sgLocalBase8_V,sgE17D_mod]
theorem sgLocalFs_other (tag:Fin 16)(pos:Bool)(i:Fin 7)(h0:i≠0)(h2:i≠2):
 sgLocalFs tag pos i=rowFaces (sgLocalRow8 tag pos i):=by
 simp only [sgLocalFs,if_neg h0,if_neg h2]
theorem sgLocalFs_N (tag:Fin 16)(pos:Bool):
 sgLocalFs tag pos 1=NrowFaces sgNMask (sgTail 57) (sgTail 58) (sgTail 59) (sgTail 60) (sgTail 61) (sgTail 62) (sgTail 63) (sgTail 64) (sgTail 65) (sgTail 68) (sgTail 69) (sgLocalShift8 tag pos 1):=by
 rw [sgLocalFs_other tag pos 1 (by decide) (by decide),sgLocalRow8_N]
 rfl
theorem sgLocalFs_D (tag:Fin 16)(pos:Bool):
 sgLocalFs tag pos 3=rowFaces (splitPolyRow (sgLocalMask 3) sgRowD (sgLocalShift8 tag pos 3)):=by
 rw [sgLocalFs_other tag pos 3 (by decide) (by decide),sgLocalRow8_other tag pos 3 (by decide) (by decide),sgLocalBase8_D]
theorem sgLocalFs_B_zero (tag:Fin 16)(pos:Bool)(j:Fin 7):
 (sgLocalFs tag pos 0 j).eval 0=0:=by
 rw [sgLocalFs_B]
 exact correctedFace_eval0 _ _ _ _ _ _ (by decide) (BslotBase_faces _ _ _ _ _ _ _ _ _ _ sgE17B_rel) j
theorem sgLocalFs_V_zero (tag:Fin 16)(pos:Bool)(j:Fin 7):
 (sgLocalFs tag pos 2 j).eval 0=0:=by
 rw [sgLocalFs_V]
 exact correctedFace_eval0 _ _ _ _ _ _ (by decide) (VslotBase_faces _ _ _ _ _ _ _ _ _ _ sgE17D_rel) j
theorem sgLocalFs_N_zero (tag:Fin 16)(pos:Bool)(j:Fin 7):
 (sgLocalFs tag pos 1 j).eval 0=0:=by
 rw [sgLocalFs_N,←coeff_zero_eq_eval_zero]
 exact NrowFaces_coeff0 (R:=SevenGammaR) sgNMask (sgTail 57) (sgTail 58) (sgTail 59) (sgTail 60) (sgTail 61) (sgTail 62) (sgTail 63) (sgTail 64) (sgTail 65) (sgTail 68) (sgTail 69) (sgLocalShift8 tag pos 1) j
theorem sgLocalFs_D_zero (tag:Fin 16)(pos:Bool)(j:Fin 7):
 (sgLocalFs tag pos 3 j).eval 0=0:=by
 rw [sgLocalFs_D]
 exact rawFace_eval0_zero _ _ _ (DslotBase_faces _ _ _ _ _ _ _ sgF8_shape) j
theorem sgLocalWraw_strip (tag:Fin 16)(pos:Bool)(i:Fin 7)(h:i.val<4):
 sgLocalWraw tag pos i=fun j=>X^3*sgLocalWstrip tag pos i j:=by
 have h6:i≠6:=by intro hi;subst i;omega
 unfold sgLocalWraw sgLocalWstrip
 rw [if_neg h6]
 apply rawSeed_X3_factor
 intro j
 fin_cases i
 · exact sgLocalFs_B_zero tag pos j
 · exact sgLocalFs_N_zero tag pos j
 · exact sgLocalFs_V_zero tag pos j
 · exact sgLocalFs_D_zero tag pos j
 · exact False.elim ((by decide : ¬((4 : Fin 7).val<4)) h)
 · exact False.elim ((by decide : ¬((5 : Fin 7).val<4)) h)
 · exact False.elim ((by decide : ¬((6 : Fin 7).val<4)) h)
theorem sgLocalWstrip_N (tag:Fin 16)(pos:Bool):
 sgLocalWstrip tag pos 1=NstripW sgNMask (sgTail 57) (sgTail 58) (sgTail 59) (sgTail 60) (sgTail 61) (sgTail 62) (sgTail 63) (sgTail 64) (sgTail 65) (sgTail 68) (sgTail 69) (sgLocalShift8 tag pos 1):=by
 unfold sgLocalWstrip NstripW NstripFaces
 rw [sgLocalFs_N,sgLocalRow8_N]
theorem sgLocalWraw_n1 (tag:Fin 16)(pos:Bool):
 sgLocalWraw tag pos 4=faceSeedRow (splitPolyRow sgLamSplit1 sgRow1 (sgLocalShift8 tag pos 4)):=by
 rw [sgLocalWraw,if_neg (show (4:Fin 7)≠6 by decide),sgLocalFs_other tag pos 4 (by decide) (by decide),rowSeedWithFaces_actual,sgLocalRow8_other tag pos 4 (by decide) (by decide),sgLocalMask_n1,sgLocalBase8_n1]
theorem sgLocalWraw_n0 (tag:Fin 16)(pos:Bool):
 sgLocalWraw tag pos 5=faceSeedRow (splitPolyRow sgLamSplit0 (sgRow0 tag) (sgLocalShift8 tag pos 5)):=by
 rw [sgLocalWraw,if_neg (show (5:Fin 7)≠6 by decide),sgLocalFs_other tag pos 5 (by decide) (by decide),rowSeedWithFaces_actual,sgLocalRow8_other tag pos 5 (by decide) (by decide),sgLocalMask_n0,sgLocalBase8_n0]
theorem sgLocalWraw_Gamma (tag:Fin 16)(pos:Bool):
 sgLocalWraw tag pos 6=sgGammaLocalSeed (sgLocalShift8 tag pos 6):=by simp only [sgLocalWraw,if_pos rfl,if_true]
#print axioms sgLocalFs_B_zero
#print axioms sgLocalFs_V_zero
#print axioms sgLocalFs_N_zero
#print axioms sgLocalFs_D_zero
#print axioms sgLocalWraw_strip
#print axioms sgLocalWstrip_N
#print axioms sgLocalWraw_n1
#print axioms sgLocalWraw_n0
#print axioms sgLocalWraw_Gamma
end AtlasD6SevenActual



