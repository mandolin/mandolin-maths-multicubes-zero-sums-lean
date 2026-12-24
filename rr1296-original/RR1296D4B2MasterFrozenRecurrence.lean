import RR1296D4B2MasterFrozenData
import RR1296D4B2MasterFastRawVec
import RR1296D4B2MasterTableContract
namespace RR1296D4B2MasterFrozenRecurrence
open RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawSteps RR1296D4B2MasterRawVecProducts RR1296D4B2MasterFastRawVec RR1296D4B2MasterFrozenData RR1296D4B2MasterTableContract Polynomial AdjoinRoot
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
lemma weierX0_zero:weierX0 0=vOne:=by decide +kernel
lemma weierX1_zero:weierX1 0=vOne:=by decide +kernel
lemma quarticX0_zero:quarticX0 0=vOne:=by decide +kernel
lemma quarticX1_zero:quarticX1 0=vOne:=by decide +kernel
lemma quarticZ0_zero:quarticZPow0 0=vOne:=by decide +kernel
lemma quarticZ1_zero:quarticZPow1 0=vOne:=by decide +kernel
lemma weierX0_step:∀j:Fin 26,weierX0 j.succ=fstep2 weierD0 (weierX0 j.castSucc):=by decide +kernel
lemma weierX1_step:∀j:Fin 26,weierX1 j.succ=fstep2 weierD1 (weierX1 j.castSucc):=by decide +kernel
lemma quarticX0_step:∀j:Fin 28,quarticX0 j.succ=fstep4 quarticD0 (quarticX0 j.castSucc):=by decide +kernel
lemma quarticX1_step:∀j:Fin 28,quarticX1 j.succ=fstep4 quarticD1 (quarticX1 j.castSucc):=by decide +kernel
lemma quarticZ0_step:∀j:Fin 4,quarticZPow0 j.succ=fvMul (fstep4 quarticD0) (quarticZPow0 j.castSucc) quarticZ0:=by decide +kernel
lemma quarticZ1_step:∀j:Fin 4,quarticZPow1 j.succ=fvMul (fstep4 quarticD1) (quarticZPow1 j.castSucc) quarticZ1:=by decide +kernel
variable {K:Type*}[Field K][CharZero K]
lemma weierX0_correct (u i:K)(hu:u^3=2)(hi:i^2= -1)(j:Fin 27):
 mk (monicD u i weierD0) (pv u i (weierX0 j))=(mk (monicD u i weierD0) X)^j.val:=by
 apply table_mk_power u i _ _ (step2 weierD0) (step2_mk u i hu hi weierD0) weierX0 weierX0_zero _ (by decide) j
 intro k;rw [weierX0_step,fstep2_eq]
lemma weierX1_correct (u i:K)(hu:u^3=2)(hi:i^2= -1)(j:Fin 27):
 mk (monicD u i weierD1) (pv u i (weierX1 j))=(mk (monicD u i weierD1) X)^j.val:=by
 apply table_mk_power u i _ _ (step2 weierD1) (step2_mk u i hu hi weierD1) weierX1 weierX1_zero _ (by decide) j
 intro k;rw [weierX1_step,fstep2_eq]
lemma quarticX0_correct (u i:K)(hu:u^3=2)(hi:i^2= -1)(j:Fin 29):
 mk (monicD u i quarticD0) (pv u i (quarticX0 j))=(mk (monicD u i quarticD0) X)^j.val:=by
 apply table_mk_power u i _ _ (step4 quarticD0) (step4_mk u i hu hi quarticD0) quarticX0 quarticX0_zero _ (by decide) j
 intro k;rw [quarticX0_step,fstep4_eq]
lemma quarticX1_correct (u i:K)(hu:u^3=2)(hi:i^2= -1)(j:Fin 29):
 mk (monicD u i quarticD1) (pv u i (quarticX1 j))=(mk (monicD u i quarticD1) X)^j.val:=by
 apply table_mk_power u i _ _ (step4 quarticD1) (step4_mk u i hu hi quarticD1) quarticX1 quarticX1_zero _ (by decide) j
 intro k;rw [quarticX1_step,fstep4_eq]
lemma quarticZ0_correct (u i:K)(hu:u^3=2)(hi:i^2= -1)(j:Fin 5):
 mk (monicD u i quarticD0) (pv u i (quarticZPow0 j))=(mk (monicD u i quarticD0) (pv u i quarticZ0))^j.val:=by
 let D:=monicD u i quarticD0
 have H:∀v,mk D (pv u i (vMul (step4 quarticD0) v quarticZ0))=
    mk D (pv u i quarticZ0)*mk D (pv u i v):=by
  intro v;rw [vmul_mk u i hu hi D _ (step4_mk u i hu hi quarticD0),mul_comm]
 apply table_mk_power u i D _ _ H quarticZPow0 quarticZ0_zero _ (by decide) j
 intro k;rw [quarticZ0_step,fvMul4_eq]
lemma quarticZ1_correct (u i:K)(hu:u^3=2)(hi:i^2= -1)(j:Fin 5):
 mk (monicD u i quarticD1) (pv u i (quarticZPow1 j))=(mk (monicD u i quarticD1) (pv u i quarticZ1))^j.val:=by
 let D:=monicD u i quarticD1
 have H:∀v,mk D (pv u i (vMul (step4 quarticD1) v quarticZ1))=
    mk D (pv u i quarticZ1)*mk D (pv u i v):=by
  intro v;rw [vmul_mk u i hu hi D _ (step4_mk u i hu hi quarticD1),mul_comm]
 apply table_mk_power u i D _ _ H quarticZPow1 quarticZ1_zero _ (by decide) j
 intro k;rw [quarticZ1_step,fvMul4_eq]
#print axioms weierX0_correct
#print axioms weierX1_correct
#print axioms quarticX0_correct
#print axioms quarticX1_correct
#print axioms quarticZ0_correct
#print axioms quarticZ1_correct
end RR1296D4B2MasterFrozenRecurrence

