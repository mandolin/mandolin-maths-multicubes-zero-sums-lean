import RR1296D4B2MasterModSample
import RR1296D4B2QuarticProductData1
namespace RR1296D4B2MasterModQuarticTable1
open Multicubes RR1296D4B2MasterModSample RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawSteps RR1296D4B2MasterFrozenData RR1296D4B2QuarticProductData1
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
def modVec {n:Nat}(v:RV n):Fin n→Sample:=fun k=>modRaw (v k)
def D:Fin 4→Sample:=rrFourJetD 42704 (-1)
def Z:Fin 4→Sample:=rrFourJetZ 42704 (-1)
lemma actualZPow:∀b:Fin 5,modVec (quarticZPow1 b)=rrFourPow D Z b.val:=by decide +kernel
lemma productMod_zero:∀b:Fin 5,modVec (productTable b 0)=rrFourPow D Z b.val:=by decide +kernel
lemma productMod_step0:∀a:Fin 28,modVec (row0 a.succ)=rrFourStep D (modVec (row0 a.castSucc)):=by decide +kernel
lemma productMod_step1:∀a:Fin 28,modVec (row1 a.succ)=rrFourStep D (modVec (row1 a.castSucc)):=by decide +kernel
lemma productMod_step2:∀a:Fin 28,modVec (row2 a.succ)=rrFourStep D (modVec (row2 a.castSucc)):=by decide +kernel
lemma productMod_step3:∀a:Fin 28,modVec (row3 a.succ)=rrFourStep D (modVec (row3 a.castSucc)):=by decide +kernel
lemma productMod_step4:∀a:Fin 28,modVec (row4 a.succ)=rrFourStep D (modVec (row4 a.castSucc)):=by decide +kernel
lemma productMod_step (b:Fin 5)(a:Fin 28):modVec (productTable b a.succ)=rrFourStep D (modVec (productTable b a.castSucc)):=by
 fin_cases b
 · exact productMod_step0 a
 · exact productMod_step1 a
 · exact productMod_step2 a
 · exact productMod_step3 a
 · exact productMod_step4 a
lemma productMod_semantic (b:Fin 5)(a:Fin 29):modVec (productTable b a)=rrFourIter D (rrFourPow D Z b.val) a.val:=by
 induction a using Fin.induction with
 | zero=>exact productMod_zero b
 | succ a ih=>
   rw [productMod_step,ih]
   rfl
lemma productModCoeff (a:Fin 29)(b:Fin 5)(k:Fin 4):
 modRaw (productTable b a k)=rrFourMonomialCoeff D Z a.val b.val k:=
 congrFun (productMod_semantic b a) k
#print axioms productMod_zero
#print axioms productMod_step
#print axioms productModCoeff
end RR1296D4B2MasterModQuarticTable1

