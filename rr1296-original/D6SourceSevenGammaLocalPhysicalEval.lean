import D6SourceSevenActualPhysicalRows
import D6SourceSevenJetCutComposition
import D6SourceSevenGammaBVDActual
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial AtlasD6SevenInterface
noncomputable local instance sgLocalEvalCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
def sgLocalIdx (i:Fin 7):Fin 9:=⟨i.val,by omega⟩
def sgLocalExp (i:Fin 7):Nat:=1+if i.val=1 then 1 else 0
noncomputable def sgLocalMask (i:Fin 7):SevenGammaR:=mask9 sgM9 sgMasks (sgLocalIdx i)
noncomputable def sgLocalBase8 (tag:Fin 16)(pos:Bool)(i:Fin 7):Fin 8→SevenGammaR:=
 fun j=>sgRows tag pos (sgLocalIdx i) (sgRowIdx j)
noncomputable def sgLocalShift8 (tag:Fin 16)(pos:Bool)(i:Fin 7):Fin 8→SevenGammaR[X]:=
 fun j=>C (sgShift8 (sgRows tag pos) sgNoise (sgLocalIdx i) j)
noncomputable def sgLocalRow8 (tag:Fin 16)(pos:Bool)(i:Fin 7):Fin 8→SevenGammaR[X]:=
 let lam:=sgLocalMask i
 let sh:=sgLocalShift8 tag pos i
 if i=1 then NrowWeighted lam (sgTail 57) (sgTail 58) (sgTail 59) (sgTail 60) (sgTail 61) (sgTail 62) (sgTail 63) (sgTail 64) (sgTail 65) (sgTail 68) (sgTail 69) sh
 else if i=6 then gammaWeightedRow lam sgS sgH sgZ (sgTail 93) (sgTail 94) (sgTail 95) (sgTail 96) (sgTail 97) sh
 else splitPolyRow lam (sgLocalBase8 tag pos i) sh
theorem sgLocalBase8_N (tag:Fin 16)(pos:Bool):sgLocalBase8 tag pos 1=sgRowN:=by funext j;fin_cases j <;> rfl
theorem sgLocalBase8_Gamma (tag:Fin 16)(pos:Bool):sgLocalBase8 tag pos 6=sgRowGamma:=by funext j;fin_cases j <;> rfl
theorem sgLocalBase8_B (tag:Fin 16)(pos:Bool):sgLocalBase8 tag pos 0=sgRowB:=by funext j;fin_cases j <;> rfl
theorem sgLocalBase8_V (tag:Fin 16)(pos:Bool):sgLocalBase8 tag pos 2=sgRowV:=by funext j;fin_cases j <;> rfl
theorem sgLocalBase8_D (tag:Fin 16)(pos:Bool):sgLocalBase8 tag pos 3=sgRowD:=by funext j;fin_cases j <;> rfl
theorem sgLocalBase8_n1 (tag:Fin 16)(pos:Bool):sgLocalBase8 tag pos 4=sgRow1:=by funext j;fin_cases j <;> rfl
theorem sgLocalBase8_n0 (tag:Fin 16)(pos:Bool):sgLocalBase8 tag pos 5=sgRow0 tag:=by funext j;fin_cases j <;> rfl
theorem sgLocalM (i:Fin 7):sgM9 (sgLocalIdx i)=(sgMods i)^sgLocalExp i:=by fin_cases i <;> rfl
theorem sgLocalMask_N:sgLocalMask 1=sgNMask:=sgN_actual_mask
theorem sgLocalMask_n1:sgLocalMask 4=sgLamSplit1:=by
 have hf:Finset.univ.erase (4:Fin 9)=({0,1,2,3,5,6,7,8}:Finset (Fin 9)):=by decide
 unfold sgLocalMask mask9 sgLocalIdx
 change sgMasks 4*∏ h∈Finset.univ.erase (4:Fin 9),sgM9 h=sgLamSplit1
 rw [hf]
 simp [sgM9,M9,sgMasks,sgLamSplit1]
 ring
theorem sgLocalMask_n0:sgLocalMask 5=sgLamSplit0:=by
 have hf:Finset.univ.erase (5:Fin 9)=({0,1,2,3,4,6,7,8}:Finset (Fin 9)):=by decide
 unfold sgLocalMask mask9 sgLocalIdx
 change sgMasks 5*∏ h∈Finset.univ.erase (5:Fin 9),sgM9 h=sgLamSplit0
 rw [hf]
 simp [sgM9,M9,sgMasks,sgLamSplit0]
 ring
theorem sgLocalMask_Gamma:sgLocalMask 6=sgLamGamma:=by
 have hf:Finset.univ.erase (6:Fin 9)=({0,1,2,3,4,5,7,8}:Finset (Fin 9)):=by decide
 unfold sgLocalMask mask9 sgLocalIdx
 change sgMasks 6*∏ h∈Finset.univ.erase (6:Fin 9),sgM9 h=sgLamGamma
 rw [hf]
 simp [sgM9,M9,sgMasks,sgLamGamma]
 ring
theorem splitPolyRow_eval_any {R:Type*}[CommRing R](lam n:R)(row:Fin 8→R)(sh:Fin 8→R[X])(j:Fin 8):
 (splitPolyRow lam row sh j).eval n=u2Weighted lam row j+n*(sh j).eval n:=by simp [splitPolyRow]
theorem NrowWeighted_eval_any {R:Type*}[CommRing R](lam n u rho da b de s dh z g k l:R)(sh:Fin 8→R[X])(j:Fin 8):
 (NrowWeighted lam u rho da b de s dh z g k l sh j).eval n=
 u2Weighted lam (NslotBase n u rho da b de s dh z g k l) j+n^2*(sh j).eval n:=by
 fin_cases j <;> simp [NrowWeighted,NslotBase,u2Weighted,unit2Weights] <;> ring
theorem gammaWeightedRow_eval_actual (lam n:SevenGammaR)(sh:Fin 8→SevenGammaR[X])(j:Fin 8):
 (gammaWeightedRow lam sgS sgH sgZ (sgTail 93) (sgTail 94) (sgTail 95) (sgTail 96) (sgTail 97) sh j).eval n=
 u2Weighted lam sgRowGamma j+n*(sh j).eval n:=by
 fin_cases j <;> simp [gammaWeightedRow,sgRowGamma,u2Weighted,unit2Weights] <;> ring
theorem sgLocalRow8_at_modulus (tag:Fin 16)(pos:Bool)(i:Fin 7)(j:Fin 8):
 (sgLocalRow8 tag pos i j).eval (sgMods i)=sgCommon8 (sgRows tag pos) sgNoise j:=by
 have h:=actual_common_crt sgM9 sgMasks (sgRows tag pos) sgNoise (sgLocalIdx i) (sgRowIdx j)
 rw [sgLocalM,sgRowWeight] at h
 change sgCommon8 (sgRows tag pos) sgNoise j=(sgLocalMask i)^unit2Weights j*(sgLocalBase8 tag pos i j)+(sgMods i)^sgLocalExp i*sgShift8 (sgRows tag pos) sgNoise (sgLocalIdx i) j at h
 rw [h]
 unfold sgLocalRow8
 by_cases h1:i=1
 · subst i
   rw [if_pos rfl,NrowWeighted_eval_any,sgLocalBase8_N]
   simp only [u2Weighted,sgLocalShift8,eval_C]
   rw [show sgLocalExp 1=2 by decide]
   rfl
 · rw [if_neg h1]
   by_cases h6:i=6
   · subst i
     rw [if_pos rfl,gammaWeightedRow_eval_actual,sgLocalBase8_Gamma]
     simp only [u2Weighted,sgLocalShift8,eval_C]
     rw [show sgLocalExp 6=1 by decide,pow_one]
   · rw [if_neg h6,splitPolyRow_eval_any]
     have he:sgLocalExp i=1:=by
       unfold sgLocalExp
       have hn:i.val≠1:=fun hh=>h1 (Fin.ext hh)
       simp [hn]
     rw [he,pow_one]
     simp only [u2Weighted,sgLocalShift8,eval_C]
noncomputable def sgLocalPort (tag:Fin 16)(pos:Bool)(i:Fin 7)(j:Fin 12):SevenGammaR[X]:=
 C (sgLocalMask i)*C (sgRows tag pos (sgLocalIdx i) j)+X^(sgLocalExp i)*C (deltaCoord sgM9 sgMasks (sgRows tag pos) sgNoise (sgLocalIdx i) j)
theorem sgLocalPort_at_modulus (tag:Fin 16)(pos:Bool)(i:Fin 7)(j:Fin 12)(h:sevenWeights j=1):
 (sgLocalPort tag pos i j).eval (sgMods i)=sgCommon12 tag pos j:=by
 unfold sgLocalPort sgCommon12
 have hc:=actual_common_crt sgM9 sgMasks (sgRows tag pos) sgNoise (sgLocalIdx i) j
 rw [sgLocalM,h,pow_one] at hc
 simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]
 exact hc.symm
noncomputable def sgLocalL1 (tag:Fin 16)(pos:Bool)(i:Fin 7):Fin 5→SevenGammaR[X]:=
 let p:=sgLocalPort tag pos i
 ![p 8,-p 8,p 9,-p 9,0]
noncomputable def sgLocalL2 (tag:Fin 16)(pos:Bool)(i:Fin 7):Fin 5→SevenGammaR[X]:=
 let p:=sgLocalPort tag pos i
 ![p 10,p 11,-p 10,0,-p 11]
theorem sgLocalL1_at_modulus (tag:Fin 16)(pos:Bool)(i:Fin 7):eval5 (sgMods i) (sgLocalL1 tag pos i)=sgL1 tag pos:=by
 funext j
 fin_cases j <;> simp [eval5,sgLocalL1,sgL1] <;> apply sgLocalPort_at_modulus <;> decide
theorem sgLocalL2_at_modulus (tag:Fin 16)(pos:Bool)(i:Fin 7):eval5 (sgMods i) (sgLocalL2 tag pos i)=sgL2 tag pos:=by
 funext j
 fin_cases j <;> simp [eval5,sgLocalL2,sgL2] <;> apply sgLocalPort_at_modulus <;> decide
#print axioms sgLocalMask_N
#print axioms sgLocalMask_n1
#print axioms sgLocalMask_n0
#print axioms sgLocalMask_Gamma
#print axioms sgLocalRow8_at_modulus
#print axioms sgLocalL1_at_modulus
#print axioms sgLocalL2_at_modulus
end AtlasD6SevenActual



