import D6SourceSevenGammaModuliActual
import D6SourceSevenSplitGenericGuards
set_option linter.all false
namespace AtlasD6SevenActual
open AtlasD6SevenInterface Polynomial
noncomputable local instance sgSplitCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
def split_eval_val (i:Fin 3⊕Fin 149):ℤ:=match i with
 | Sum.inl j=>if j=0 then 1 else 0
 | Sum.inr j=>if j=11 ∨ j=28 then 0 else if j=89 then 2 else 1
noncomputable def split_eval_base:MvPolynomial (Fin 3⊕Fin 149) ℤ→+*ℤ:=MvPolynomial.eval split_eval_val
theorem split_eval_base_gammaP:split_eval_base (gammaP (Fin 149) ℤ)=1:=by simp [split_eval_base,split_eval_val,gammaP]
noncomputable def split_eval:SevenGammaR→+*ℤ:=interfaceEval (gammaP (Fin 149) ℤ) split_eval_base 1 1 (by rw [split_eval_base_gammaP];ring)
theorem split_eval_tail (j:Fin 149):split_eval (sgTail j)=if j=11∨j=28 then 0 else if j=89 then 2 else 1:=by
 unfold split_eval sgTail
 rw [interfaceEval_base]
 simp [split_eval_base,split_eval_val]
theorem split_eval_n:split_eval sgN=1:=interfaceEval_n _ _ _ _ _
theorem split_eval_nat (n:Nat):split_eval (n:SevenGammaR)=(n:ℤ):=map_natCast (R:=SevenGammaR) split_eval n
theorem split_eval_mod (i:Fin 7):split_eval (sgMods i)=1:=by
 fin_cases i <;> simp [sgMods,split_eval_n,split_eval_tail] <;>
 (apply eval_sourceModulusE17 <;> simp [split_eval_tail])
noncomputable def sgLamSplit1:SevenGammaR:=sgTail 124*sgMods 0*(sgMods 1)^2*sgMods 2*sgMods 3*sgMods 5*sgMods 6*128*9
theorem split_eval_lam1:split_eval sgLamSplit1=1152:=by
 unfold sgLamSplit1
 have ht:split_eval (sgTail 124)=1:=by rw [split_eval_tail];decide
 have h128:split_eval (128:SevenGammaR)=128:=split_eval_nat 128
 have h9:split_eval (9:SevenGammaR)=9:=split_eval_nat 9
 simp only [map_mul,map_pow,split_eval_mod,ht,h128,h9]
 norm_num
theorem sgLamSplit1_ne:sgLamSplit1≠0:=by
 intro h
 have hv:=split_eval_lam1
 rw [h,map_zero] at hv
 norm_num at hv
theorem sgSplit_tail_ne (j:Fin 149)(h11:j≠11)(h28:j≠28):sgTail j≠0:=by
 intro h
 have hh:=split_eval_tail j
 rw [h,map_zero,if_neg (not_or_intro h11 h28)] at hh
 split at hh <;> norm_num at hh
theorem sgSplit_sum_ne:sgTail 88+sgTail 89≠0:=by
 intro h
 have hv:=congrArg split_eval h
 have h88:split_eval (sgTail 88)=1:=by rw [split_eval_tail];decide
 have h89:split_eval (sgTail 89)=2:=by rw [split_eval_tail];decide
 rw [map_add,map_zero,h88,h89] at hv
 norm_num at hv
theorem sgSplit_diff_ne:sgTail 89-sgTail 88≠0:=by
 intro h
 have hv:=congrArg split_eval h
 have h88:split_eval (sgTail 88)=1:=by rw [split_eval_tail];decide
 have h89:split_eval (sgTail 89)=2:=by rw [split_eval_tail];decide
 rw [map_sub,map_zero,h88,h89] at hv
 norm_num at hv
theorem sgSplit1_local_order6 (sh:Fin 8→SevenGammaR[X])(si sj sk sl:SevenGammaR[X])(A:Fin 5→SevenGammaR[X])(j:Fin 5):
 X^6∣secTriple A (sourceL1 sgLamSplit1 (sgTail 88) (sgTail 89) si sj) (sourceL2 sgLamSplit1 1 0 sk sl)
   (faceSeedRow (splitPolyRow sgLamSplit1 (splitSourceRow (split1W (sgTail 88) (sgTail 89)) 1 (sgTail 85) (sgTail 86) (sgTail 87)) sh)) j:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain _
 letI : CharZero SevenGammaR:=SevenGammaCharZero
 have hrho:=sgSplit_tail_ne 85 (by decide) (by decide)
 have hell:=sgSplit_tail_ne 86 (by decide) (by decide)
 have hr:=sgSplit_tail_ne 87 (by decide) (by decide)
 exact split1_actual_local_order6 sgLamSplit1 (sgTail 85) (sgTail 86) (sgTail 87) (sgTail 88) (sgTail 89) sh si sj sk sl A 
   (split1_sourceV_ne _ _ _ hrho sgSplit_sum_ne) 
   (split1_sourceG_ne _ _ _ hrho sgSplit_sum_ne sgSplit_diff_ne) 
   (split1_source_contact_nonzero _ _ _ _ _ _ hrho sgLamSplit1_ne hell hr sgSplit_sum_ne sgSplit_diff_ne) j
#print axioms split_eval_lam1
#print axioms sgSplit_sum_ne
#print axioms sgSplit1_local_order6
end AtlasD6SevenActual

