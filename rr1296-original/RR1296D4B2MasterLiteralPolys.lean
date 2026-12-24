import RR1296D4B2MasterFrozenData
import RR1296D4B2OldQuarticSourcePolys
namespace RR1296D4B2MasterLiteralPolys
open Polynomial GammaActualKxLane RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawSteps RR1296D4B2MasterFrozenData RR1296D4B2OldQuarticSourcePolys
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1400000
lemma weier_c_sq (u i:K)(hu:u^3=2)(hi:i^2= -1):(u^2*i/2)^2= -u/2:=by
 rw [div_pow,mul_pow,hi,←pow_mul]
 have H:u^4=2*u:=by rw [pow_succ,hu]
 change u^4*(-1)/(2:K)^2=_
 rw [H];ring
lemma weierD0_literal (u i:K)(hu:u^3=2)(hi:i^2= -1):
 monicD u i weierD0=X^2-C ((u^2*i/2)^2):=by
 rw [weier_c_sq u i hu hi]
 simp [monicD,pv,weierD0,emb,value,mon,Fin.sum_univ_succ,sub_eq_add_neg,←map_neg,div_eq_mul_inv,mul_comm]
lemma weierD1_literal (u i:K)(hu:u^3=2)(hi:i^2= -1):monicD u i weierD1=X^2+C (u^2*i/2)*X+C ((u^2*i/2)^2):=by
 rw [weier_c_sq u i hu hi]
 have h0:emb u i (weierD1 0)=-u/2:=by
  change emb u i ![0,(-1/2),0,0,0,0] = -u/2
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 have h1:emb u i (weierD1 1)=u^2*i/2:=by
  change emb u i ![0,0,0,0,0,1/2] = u^2*i/2
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 simp only [monicD,pv,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change X^2+(C (emb u i (weierD1 0))*X^0 + (C (emb u i (weierD1 1))*X^1)) = _
 rw [h0,h1]
 simp [cD,cZ] <;> ring
lemma quarticD0_literal (u i:K):monicD u i quarticD0=cD u false:=by
 have h0:emb u i (quarticD0 0)=u^2/2:=by
  change emb u i ![0,0,1/2,0,0,0] = u^2/2
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 have h1:emb u i (quarticD0 1)=1*(1+u+u^2/2):=by
  change emb u i ![1,1,1/2,0,0,0] = 1*(1+u+u^2/2)
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 have h2:emb u i (quarticD0 2)=2+u+u^2/2:=by
  change emb u i ![2,1,1/2,0,0,0] = 2+u+u^2/2
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 have h3:emb u i (quarticD0 3)=1*(u+u^2):=by
  change emb u i ![0,1,1,0,0,0] = 1*(u+u^2)
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 simp only [monicD,pv,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change X^4+(C (emb u i (quarticD0 0))*X^0 + (C (emb u i (quarticD0 1))*X^1 + (C (emb u i (quarticD0 2))*X^2 + (C (emb u i (quarticD0 3))*X^3)))) = _
 rw [h0,h1,h2,h3]
 simp [cD,cZ] <;> ring
lemma quarticD1_literal (u i:K):monicD u i quarticD1=cD u true:=by
 have h0:emb u i (quarticD1 0)=u^2/2:=by
  change emb u i ![0,0,1/2,0,0,0] = u^2/2
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 have h1:emb u i (quarticD1 1)=-1*(1+u+u^2/2):=by
  change emb u i ![(-1),(-1),(-1/2),0,0,0] = -1*(1+u+u^2/2)
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 have h2:emb u i (quarticD1 2)=2+u+u^2/2:=by
  change emb u i ![2,1,1/2,0,0,0] = 2+u+u^2/2
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 have h3:emb u i (quarticD1 3)=-1*(u+u^2):=by
  change emb u i ![0,(-1),(-1),0,0,0] = -1*(u+u^2)
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 simp only [monicD,pv,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change X^4+(C (emb u i (quarticD1 0))*X^0 + (C (emb u i (quarticD1 1))*X^1 + (C (emb u i (quarticD1 2))*X^2 + (C (emb u i (quarticD1 3))*X^3)))) = _
 rw [h0,h1,h2,h3]
 simp [cD,cZ] <;> ring
lemma quarticZ0_literal (u i:K):pv u i quarticZ0=cZ u false:=by
 have h0:emb u i (quarticZ0 0)=-1-u/2-u^2/2:=by
  change emb u i ![(-1),(-1/2),(-1/2),0,0,0] = -1-u/2-u^2/2
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 have h1:emb u i (quarticZ0 1)=1*(-2-3*u/2-u^2):=by
  change emb u i ![(-2),(-3/2),(-1),0,0,0] = 1*(-2-3*u/2-u^2)
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 have h2:emb u i (quarticZ0 2)=-1-3*u/2-u^2:=by
  change emb u i ![(-1),(-3/2),(-1),0,0,0] = -1-3*u/2-u^2
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 have h3:emb u i (quarticZ0 3)=1*(-1-u^2/2):=by
  change emb u i ![(-1),0,(-1/2),0,0,0] = 1*(-1-u^2/2)
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 simp only [monicD,pv,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change C (emb u i (quarticZ0 0))*X^0 + (C (emb u i (quarticZ0 1))*X^1 + (C (emb u i (quarticZ0 2))*X^2 + (C (emb u i (quarticZ0 3))*X^3))) = _
 rw [h0,h1,h2,h3]
 simp [cD,cZ] <;> ring
lemma quarticZ1_literal (u i:K):pv u i quarticZ1=cZ u true:=by
 have h0:emb u i (quarticZ1 0)=-1-u/2-u^2/2:=by
  change emb u i ![(-1),(-1/2),(-1/2),0,0,0] = -1-u/2-u^2/2
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 have h1:emb u i (quarticZ1 1)=-1*(-2-3*u/2-u^2):=by
  change emb u i ![2,3/2,1,0,0,0] = -1*(-2-3*u/2-u^2)
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 have h2:emb u i (quarticZ1 2)=-1-3*u/2-u^2:=by
  change emb u i ![(-1),(-3/2),(-1),0,0,0] = -1-3*u/2-u^2
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 have h3:emb u i (quarticZ1 3)=-1*(-1-u^2/2):=by
  change emb u i ![1,0,1/2,0,0,0] = -1*(-1-u^2/2)
  norm_num [emb,value,mon,Fin.sum_univ_succ] <;> ring
 simp only [monicD,pv,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change C (emb u i (quarticZ1 0))*X^0 + (C (emb u i (quarticZ1 1))*X^1 + (C (emb u i (quarticZ1 2))*X^2 + (C (emb u i (quarticZ1 3))*X^3))) = _
 rw [h0,h1,h2,h3]
 simp [cD,cZ] <;> ring
#print axioms weierD0_literal
#print axioms weierD1_literal
#print axioms quarticD0_literal
#print axioms quarticD1_literal
#print axioms quarticZ0_literal
#print axioms quarticZ1_literal
end RR1296D4B2MasterLiteralPolys

