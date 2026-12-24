import D6SourceSevenA0Witness
import D6SourceSevenGammaModuliActual
set_option linter.all false
namespace AtlasD6SevenActual
open AtlasD6SevenInterface Polynomial
noncomputable local instance sgSplit0CR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
noncomputable def sgA0 (i:Fin 16):Fin 5→SevenGammaR:=A0 i (sgTail 42) (sgTail 43) (sgTail 44)
noncomputable def sgC0 (i:Fin 16):SevenGammaR:=((anchors i).c:SevenGammaR)+((anchors i).L:SevenGammaR)*sgTail 42
noncomputable def sgW0 (i:Fin 16):Fin 5→SevenGammaR:=split0W (sgA0 i)
noncomputable def sgLamSplit0:SevenGammaR:=sgTail 125*sgMods 0*(sgMods 1)^2*sgMods 2*sgMods 3*sgMods 4*sgMods 6*128*9
theorem N_eval_lam0:N_eval sgLamSplit0=1152:=by
 unfold sgLamSplit0
 have ht:N_eval (sgTail 125)=1:=by rw [N_eval_tail];decide
 have h128:N_eval (128:SevenGammaR)=128:=N_eval_nat 128
 have h9:N_eval (9:SevenGammaR)=9:=N_eval_nat 9
 simp only [map_mul,map_pow,sgMods_eval,ht,h128,h9]
 norm_num
theorem sgNonzero_of_eval (x:SevenGammaR)(h:N_eval x≠0):x≠0:=by intro hx;exact h (by rw [hx,map_zero])
theorem N_eval_tail42:N_eval (sgTail 42)=1:=by rw [N_eval_tail];decide
theorem N_eval_tail43:N_eval (sgTail 43)=1:=by rw [N_eval_tail];decide
theorem N_eval_tail44:N_eval (sgTail 44)=1:=by rw [N_eval_tail];decide
theorem N_eval_tail90:N_eval (sgTail 90)=1:=by rw [N_eval_tail];decide
theorem N_eval_tail91:N_eval (sgTail 91)=1:=by rw [N_eval_tail];decide
theorem N_eval_tail92:N_eval (sgTail 92)=1:=by rw [N_eval_tail];decide
theorem N_eval_int (z:ℤ):N_eval (z:SevenGammaR)=z:=map_intCast (α:=SevenGammaR) N_eval z
theorem N_eval_sgC0 (i:Fin 16):N_eval (sgC0 i)=A0witness_c i:=by
 unfold sgC0 A0witness_c
 rw [map_add,map_mul,N_eval_tail42,mul_one,N_eval_int,N_eval_int]
theorem N_eval_sgW0 (i:Fin 16)(j:Fin 5):N_eval (sgW0 i j)=A0witnessPre i j:=by
 unfold sgW0 sgA0
 rw [split0W_A0]
 exact A0pre_eval_all_one (R:=SevenGammaR) N_eval i (sgTail 42) (sgTail 43) (sgTail 44) N_eval_tail42 N_eval_tail43 N_eval_tail44 j
theorem N_eval_sgV0 (i:Fin 16):N_eval (sourceV (sgW0 i) (sgTail 90))=A0witness_V i:=by
 unfold sourceV A0witness_V
 rw [map_add,map_mul,map_mul,N_eval_sgW0,N_eval_sgW0,N_eval_tail90] <;> rfl
theorem N_eval_sgX0 (i:Fin 16):N_eval (sourceX (sgW0 i) (sgTail 90))=A0witness_X i:=by
 unfold sourceX A0witness_X
 rw [map_sub,map_mul,map_mul,N_eval_sgW0,N_eval_sgW0,N_eval_tail90] <;> rfl
theorem N_eval_sgY0 (i:Fin 16):N_eval (sourceY (sgW0 i) (sgTail 90))=A0witness_Y i:=by
 unfold sourceY A0witness_Y
 rw [map_sub,map_mul,map_mul,N_eval_sgW0,N_eval_sgW0,N_eval_tail90] <;> rfl
theorem N_eval_sgB0 (i:Fin 16):N_eval (sourceB (sgW0 i) (sgTail 90))=A0witness_B i:=by
 unfold sourceB A0witness_B
 rw [map_mul,N_eval_sgW0,N_eval_tail90] <;> rfl <;> rfl
theorem N_eval_sgG0 (i:Fin 16):
 N_eval (splitG0 (sgC0 i) (sourceV (sgW0 i) (sgTail 90)) (sourceX (sgW0 i) (sgTail 90)) (sourceY (sgW0 i) (sgTail 90)))=
 splitG0 (A0witness_c i) (A0witness_V i) (A0witness_X i) (A0witness_Y i):=by
 unfold splitG0
 have h64:N_eval (64:SevenGammaR)=64:=N_eval_nat 64
 simp only [map_mul,map_add,h64,N_eval_sgC0,N_eval_sgV0,N_eval_sgX0,N_eval_sgY0]
theorem N_eval_sgd0 (i:Fin 16):N_eval (splitActualD4 (sgC0 i) (sourceV (sgW0 i) (sgTail 90)))=A0witness_d i:=by
 unfold splitActualD4 A0witness_d
 simp only [map_mul,map_pow,map_neg,map_sub,N_eval_sgC0,N_eval_sgV0] <;> rfl
theorem N_eval_sgJ0 (i:Fin 16):N_eval (splitJ0 (splitActualD4 (sgC0 i) (sourceV (sgW0 i) (sgTail 90))) (sgTail 91))=splitJ0 (A0witness_d i) 1:=by
 unfold splitJ0
 have h3:N_eval (3:SevenGammaR)=3:=N_eval_nat 3
 have h16:N_eval (16:SevenGammaR)=16:=N_eval_nat 16
 simp only [map_mul,map_add,map_pow,h3,h16,N_eval_sgd0,N_eval_tail91]
theorem N_eval_sgR0 (i:Fin 16):
 N_eval (splitR0 (splitActualD4 (sgC0 i) (sourceV (sgW0 i) (sgTail 90))) (sgTail 91) (sourceV (sgW0 i) (sgTail 90)) (sourceB (sgW0 i) (sgTail 90)))=
 splitR0 (A0witness_d i) 1 (A0witness_V i) (A0witness_B i):=by
 unfold splitR0
 have h4:N_eval (4:SevenGammaR)=4:=N_eval_nat 4
 have h16:N_eval (16:SevenGammaR)=16:=N_eval_nat 16
 simp only [map_mul,map_sub,map_pow,h4,h16,N_eval_sgd0,N_eval_tail91,N_eval_sgV0,N_eval_sgB0]
theorem sgSplit0_local_order3 (i:Fin 16)(sh:Fin 8→SevenGammaR[X])(si sj sk sl:SevenGammaR[X])(j:Fin 5):
 X^3∣secTriple (fun j=>C (sgA0 i j)) (sourceL1 sgLamSplit0 1 0 si sj) (sourceL2 sgLamSplit0 1 0 sk sl)
   (faceSeedRow (splitPolyRow sgLamSplit0 (splitSourceRow (sgW0 i) (sgC0 i) (sgTail 90) (sgTail 91) (sgTail 92)) sh)) j:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain _
 letI : CharZero SevenGammaR:=SevenGammaCharZero
 have hU:(sgW0 i) 0+(sgW0 i) 2= -(sgC0 i)^2*((sgW0 i) 1+(sgW0 i) 3):=by
   unfold sgW0 sgA0 sgC0
   rw [split0W_A0]
   exact A0pre_U_relation i (sgTail 42) (sgTail 43) (sgTail 44)
 have hC:cube (sgA0 i)=0:=A0_valid i _ _ _
 obtain ⟨cne,vne,gne,jne,rne,ane,bne⟩:=A0witness_nonzero i
 have hc:sgC0 i≠0:=sgNonzero_of_eval _ (by rw [N_eval_sgC0];exact cne)
 have hv:sourceV (sgW0 i) (sgTail 90)≠0:=sgNonzero_of_eval _ (by rw [N_eval_sgV0];exact vne)
 have hg:splitG0 (sgC0 i) (sourceV (sgW0 i) (sgTail 90)) (sourceX (sgW0 i) (sgTail 90)) (sourceY (sgW0 i) (sgTail 90))≠0:=sgNonzero_of_eval _ (by rw [N_eval_sgG0];exact gne)
 have hj:splitJ0 (splitActualD4 (sgC0 i) (sourceV (sgW0 i) (sgTail 90))) (sgTail 91)≠0:=sgNonzero_of_eval _ (by rw [N_eval_sgJ0];exact jne)
 have hr0:splitR0 (splitActualD4 (sgC0 i) (sourceV (sgW0 i) (sgTail 90))) (sgTail 91) (sourceV (sgW0 i) (sgTail 90)) (sourceB (sgW0 i) (sgTail 90))≠0:=sgNonzero_of_eval _ (by rw [N_eval_sgR0];exact rne)
 have hlam:sgLamSplit0≠0:=sgNonzero_of_eval _ (by rw [N_eval_lam0];norm_num)
 have hrho:sgTail 90≠0:=sgNonzero_of_eval _ (by rw [N_eval_tail90];norm_num)
 have hell:sgTail 91≠0:=sgNonzero_of_eval _ (by rw [N_eval_tail91];norm_num)
 have hr:sgTail 92≠0:=sgNonzero_of_eval _ (by rw [N_eval_tail92];norm_num)
 have ha:sgA0 i 2+sgA0 i 1≠0:=sgNonzero_of_eval _ (by
   change N_eval ((sgW0 i) 0+(sgW0 i) 2)≠0
   rw [map_add,N_eval_sgW0,N_eval_sgW0]
   exact ane)
 have hb:sgA0 i 1+sgA0 i 0≠0:=sgNonzero_of_eval _ (by
   change N_eval ((sgW0 i) 2+(sgW0 i) 1)≠0
   rw [map_add,N_eval_sgW0,N_eval_sgW0]
   exact bne)
 have hscale:=splitSourceScalar_nonzero (sgW0 i) sgLamSplit0 (sgC0 i) (sgTail 90) (sgTail 91) (sgTail 92) hlam hc hrho hell hr hv hg hj hr0
 have hcontact:sgLamSplit0^6*(splitSourceScalar (sgW0 i) sgLamSplit0 (sgC0 i) (sgTail 90) (sgTail 91) (sgTail 92))^4*(sgA0 i 2+sgA0 i 1)^2*(sgA0 i 1+sgA0 i 0)≠0:=
   mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hlam) (pow_ne_zero _ hscale)) (pow_ne_zero _ ha)) hb
 exact split0_actual_local_order3 (sgC0 i) sgLamSplit0 (sgTail 90) (sgTail 91) (sgTail 92) sh si sj sk sl (sgA0 i) hU hC hc hv hg hcontact j
#print axioms N_eval_sgW0
#print axioms N_eval_sgG0
#print axioms sgSplit0_local_order3
end AtlasD6SevenActual

