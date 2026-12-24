import RR1296D4B2MasterRawWeier
namespace RR1296D4B2MasterRawQuartic
open Polynomial AdjoinRoot Multicubes RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawSteps RR1296D4B2MasterRawVecProducts RR1296D4B2MasterFrozenData RR1296D4B2MasterFrozenRecurrence RR1296D4B2MasterTableContract RR1296D4B2MasterLiteralPolys RR1296D4B2MasterRawSimple RR1296D4B2MasterRawWeier RR1296D4B2MasterFastRawVec RR1296D4B2OldQuarticSourcePolys
set_option maxHeartbeats 1200000
def qVal (r:Bool)(a:Fin 29)(b:Fin 5):RV 4:=
 if r then fvMul (fstep4 quarticD1) (quarticX1 a) (quarticZPow1 b)
 else fvMul (fstep4 quarticD0) (quarticX0 a) (quarticZPow0 b)
def qRaw (r:Bool)(h:Fin 8)(j:Fin 66):Raw:=
 let a:=(masterMon j).1
 let b:=(masterMon j).2
 if hh:h.val<4 then qVal r ⟨a,by have H:=masterMon_bounds j;omega⟩ ⟨b,by have H:=masterMon_bounds j;omega⟩ ⟨h.val,hh⟩
 else
  rawScale (2*a) (qVal r ⟨a-1,by have H:=masterMon_bounds j;omega⟩ ⟨b+2,by have H:=masterMon_bounds j;omega⟩ ⟨h.val-4,by omega⟩)
    +rawScale b (qVal r ⟨a+5,by have H:=masterMon_bounds j;omega⟩ ⟨b-1,by have H:=masterMon_bounds j;omega⟩ ⟨h.val-4,by omega⟩)
variable {K:Type*}[Field K][CharZero K]
lemma quarticVal0_remainder (u i:K)(hu:u^3=2)(hi:i^2= -1)(a:Fin 29)(b:Fin 5)(k:Fin 4):
 (((X:K[X])^a.val*(cZ u false)^b.val)%ₘ (cD u false)).coeff k.val=emb u i (qVal false a b k):=by
 rw [←quarticD0_literal u i,←quarticZ0_literal u i]
 have H:=remainder_from_mk u i quarticD0 (qVal false a b) (X^a.val*(pv u i quarticZ0)^b.val) (by
  simp only [qVal,Bool.false_eq_true,if_false]
  rw [fvMul4_eq,vmul_mk u i hu hi _ _ (step4_mk u i hu hi quarticD0),quarticX0_correct u i hu hi,quarticZ0_correct u i hu hi,map_mul,map_pow,map_pow])
 rw [H,pv_coeff]
lemma quarticVal1_remainder (u i:K)(hu:u^3=2)(hi:i^2= -1)(a:Fin 29)(b:Fin 5)(k:Fin 4):
 (((X:K[X])^a.val*(cZ u true)^b.val)%ₘ (cD u true)).coeff k.val=emb u i (qVal true a b k):=by
 rw [←quarticD1_literal u i,←quarticZ1_literal u i]
 have H:=remainder_from_mk u i quarticD1 (qVal true a b) (X^a.val*(pv u i quarticZ1)^b.val) (by
  simp only [qVal,if_true]
  rw [fvMul4_eq,vmul_mk u i hu hi _ _ (step4_mk u i hu hi quarticD1),quarticX1_correct u i hu hi,quarticZ1_correct u i hu hi,map_mul,map_pow,map_pow])
 rw [H,pv_coeff]
lemma quarticVal_remainder (u i:K)(hu:u^3=2)(hi:i^2= -1)(r:Bool)(a:Fin 29)(b:Fin 5)(k:Fin 4):
 (((X:K[X])^a.val*(cZ u r)^b.val)%ₘ (cD u r)).coeff k.val=emb u i (qVal r a b k):=by
 cases r
 · exact quarticVal0_remainder u i hu hi a b k
 · exact quarticVal1_remainder u i hu hi a b k
lemma qRaw_eval (u i:K)(hu:u^3=2)(hi:i^2= -1)(r:Bool)(h:Fin 8)(j:Fin 66):
 emb u i (qRaw r h j)=rrQuarticJet u (if r then 7 else 6) h.val (masterMon j).1 (masterMon j).2:=by
 have HB:=masterMon_bounds j
 by_cases H:h.val<4
 · simp only [qRaw,dif_pos H]
   rw [←quarticVal_remainder u i hu hi]
   cases r <;> simp [rrQuarticJet,cD,cZ,H]
 · simp only [qRaw,dif_neg H]
   rw [emb_add,emb_scale_rat,emb_scale_rat,←quarticVal_remainder u i hu hi,←quarticVal_remainder u i hu hi]
   cases r <;> simp [rrQuarticJet,cD,cZ,H]
#print axioms qRaw_eval
end RR1296D4B2MasterRawQuartic
