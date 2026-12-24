import RR1296D4B2QuarticProductData1
import RR1296D4B2MasterFrozenRecurrence
namespace RR1296D4B2QuarticProductRecurrence1
open RR1296D4B2QuarticProductData1 RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawSteps RR1296D4B2MasterFrozenData RR1296D4B2MasterFrozenRecurrence RR1296D4B2MasterFastRawVec
set_option maxHeartbeats 9000000
set_option maxRecDepth 40000
lemma row0_zero:row0 0=quarticZPow1 0:=by decide +kernel
lemma row0_step:∀a:Fin 28,row0 a.succ=fstep4 quarticD1 (row0 a.castSucc):=by decide +kernel
lemma row1_zero:row1 0=quarticZPow1 1:=by decide +kernel
lemma row1_step:∀a:Fin 28,row1 a.succ=fstep4 quarticD1 (row1 a.castSucc):=by decide +kernel
lemma row2_zero:row2 0=quarticZPow1 2:=by decide +kernel
lemma row2_step:∀a:Fin 28,row2 a.succ=fstep4 quarticD1 (row2 a.castSucc):=by decide +kernel
lemma row3_zero:row3 0=quarticZPow1 3:=by decide +kernel
lemma row3_step:∀a:Fin 28,row3 a.succ=fstep4 quarticD1 (row3 a.castSucc):=by decide +kernel
lemma row4_zero:row4 0=quarticZPow1 4:=by decide +kernel
lemma row4_step:∀a:Fin 28,row4 a.succ=fstep4 quarticD1 (row4 a.castSucc):=by decide +kernel
lemma product_zero (b:Fin 5):productTable b 0=quarticZPow1 b:=by
 fin_cases b
 · exact row0_zero
 · exact row1_zero
 · exact row2_zero
 · exact row3_zero
 · exact row4_zero
lemma product_step (b:Fin 5)(a:Fin 28):productTable b a.succ=fstep4 quarticD1 (productTable b a.castSucc):=by
 fin_cases b
 · exact row0_step a
 · exact row1_step a
 · exact row2_step a
 · exact row3_step a
 · exact row4_step a
#print axioms product_zero
#print axioms product_step
end RR1296D4B2QuarticProductRecurrence1

