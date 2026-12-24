import RR1296D4B2QuarticProductRecurrence0
import RR1296D4B2QuarticProductRecurrence1
import RR1296D4B2MasterRawQuartic
namespace RR1296D4B2QuarticProductSemantic
open Polynomial AdjoinRoot Multicubes RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawSteps RR1296D4B2MasterFrozenData RR1296D4B2MasterFrozenRecurrence RR1296D4B2MasterTableContract RR1296D4B2MasterLiteralPolys RR1296D4B2MasterRawSimple RR1296D4B2MasterRawWeier RR1296D4B2MasterFastRawVec RR1296D4B2OldQuarticSourcePolys
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1500000
lemma product_semantic (u i:K)(hu:u^3=2)(hi:i^2= -1)(D Z:RV 4)(ZP:Fin 5→RV 4)(T:Fin 5→Fin 29→RV 4)
 (hZ:∀b:Fin 5,mk (monicD u i D) (pv u i (ZP b))=(mk (monicD u i D) (pv u i Z))^b.val)
 (hz:∀b,T b 0=ZP b)(hs:∀(b:Fin 5)(a:Fin 28),T b a.succ=fstep4 D (T b a.castSucc))
 (b:Fin 5)(a:Fin 29):
 mk (monicD u i D) (pv u i (T b a))=mk (monicD u i D) X^a.val*(mk (monicD u i D) (pv u i Z))^b.val:=by
 induction a using Fin.induction with
 | zero=>rw [hz,hZ];simp
 | succ a ih=>
   rw [hs,fstep4_eq,step4_mk u i hu hi,ih]
   change _=mk (monicD u i D) X^(a.val+1)*_
   rw [pow_succ]
   simp only [Fin.val_castSucc]
   ring
def qLook (r:Bool)(a:Fin 29)(b:Fin 5):RV 4:=
 if r then RR1296D4B2QuarticProductData1.productTable b a else RR1296D4B2QuarticProductData0.productTable b a
lemma qLook0_remainder (u i:K)(hu:u^3=2)(hi:i^2= -1)(a:Fin 29)(b:Fin 5)(k:Fin 4):
 (((X:K[X])^a.val*(cZ u false)^b.val)%ₘ (cD u false)).coeff k.val=emb u i (qLook false a b k):=by
 rw [←quarticD0_literal u i,←quarticZ0_literal u i]
 have H:=remainder_from_mk u i quarticD0 (qLook false a b) (X^a.val*(pv u i quarticZ0)^b.val) (by
  rw [map_mul,map_pow,map_pow]
  exact product_semantic u i hu hi quarticD0 quarticZ0 quarticZPow0 RR1296D4B2QuarticProductData0.productTable (quarticZ0_correct u i hu hi) RR1296D4B2QuarticProductRecurrence0.product_zero RR1296D4B2QuarticProductRecurrence0.product_step b a)
 rw [H,pv_coeff]
lemma qLook1_remainder (u i:K)(hu:u^3=2)(hi:i^2= -1)(a:Fin 29)(b:Fin 5)(k:Fin 4):
 (((X:K[X])^a.val*(cZ u true)^b.val)%ₘ (cD u true)).coeff k.val=emb u i (qLook true a b k):=by
 rw [←quarticD1_literal u i,←quarticZ1_literal u i]
 have H:=remainder_from_mk u i quarticD1 (qLook true a b) (X^a.val*(pv u i quarticZ1)^b.val) (by
  rw [map_mul,map_pow,map_pow]
  exact product_semantic u i hu hi quarticD1 quarticZ1 quarticZPow1 RR1296D4B2QuarticProductData1.productTable (quarticZ1_correct u i hu hi) RR1296D4B2QuarticProductRecurrence1.product_zero RR1296D4B2QuarticProductRecurrence1.product_step b a)
 rw [H,pv_coeff]
lemma qLook_remainder (u i:K)(hu:u^3=2)(hi:i^2= -1)(r:Bool)(a:Fin 29)(b:Fin 5)(k:Fin 4):
 (((X:K[X])^a.val*(cZ u r)^b.val)%ₘ (cD u r)).coeff k.val=emb u i (qLook r a b k):=by
 cases r
 · exact qLook0_remainder u i hu hi a b k
 · exact qLook1_remainder u i hu hi a b k
def qRawLook (r:Bool)(h:Fin 8)(j:Fin 66):Raw:=
 let a:=(masterMon j).1
 let b:=(masterMon j).2
 if hh:h.val<4 then qLook r ⟨a,by have H:=masterMon_bounds j;omega⟩ ⟨b,by have H:=masterMon_bounds j;omega⟩ ⟨h.val,hh⟩
 else
  rawScale (2*a) (qLook r ⟨a-1,by have H:=masterMon_bounds j;omega⟩ ⟨b+2,by have H:=masterMon_bounds j;omega⟩ ⟨h.val-4,by omega⟩)
    +rawScale b (qLook r ⟨a+5,by have H:=masterMon_bounds j;omega⟩ ⟨b-1,by have H:=masterMon_bounds j;omega⟩ ⟨h.val-4,by omega⟩)
lemma qRawLook_eval (u i:K)(hu:u^3=2)(hi:i^2= -1)(r:Bool)(h:Fin 8)(j:Fin 66):
 emb u i (qRawLook r h j)=rrQuarticJet u (if r then 7 else 6) h.val (masterMon j).1 (masterMon j).2:=by
 have HB:=masterMon_bounds j
 by_cases H:h.val<4
 · simp only [qRawLook,dif_pos H]
   rw [←qLook_remainder u i hu hi]
   cases r <;> simp [rrQuarticJet,cD,cZ,H]
 · simp only [qRawLook,dif_neg H]
   rw [emb_add,emb_scale_rat,emb_scale_rat,←qLook_remainder u i hu hi,←qLook_remainder u i hu hi]
   cases r <;> simp [rrQuarticJet,cD,cZ,H]
#print axioms product_semantic
#print axioms qRawLook_eval
end RR1296D4B2QuarticProductSemantic


