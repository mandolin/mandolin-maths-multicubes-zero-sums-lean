import D6SameRawLane
import Mathlib.Data.Rat.Cast.Order
namespace RR1296D4B2MasterRawSixEval
open GammaActualKxLane
abbrev Raw:=Fin 6→ℚ
def ratRaw (a:ℚ):Raw:=fun k=>if k=0 then a else 0
def rawU : Raw:=fun k=>if k=1 then 1 else 0
def rawI : Raw:=fun k=>if k=3 then 1 else 0
def rawQMul (a b:Raw):Raw:=rawMul a b
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 800000
noncomputable def emb (u i:K)(a:Raw):K:=value u i (fun k=>(a k:K))
lemma emb_zero (u i:K):emb u i 0=0:=by simp [emb,value]
lemma emb_add (u i:K)(a b:Raw):emb u i (a+b)=emb u i a+emb u i b:=by
 simp [emb,value,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]
lemma emb_neg (u i:K)(a:Raw):emb u i (-a)= -emb u i a:=by simp [emb,value,Pi.neg_apply,neg_mul]
lemma emb_sub (u i:K)(a b:Raw):emb u i (a-b)=emb u i a-emb u i b:=by
 rw [sub_eq_add_neg,emb_add,emb_neg,sub_eq_add_neg]
lemma emb_rat (u i:K)(a:ℚ):emb u i (ratRaw a)=(a:K):=by
 simp [emb,value,ratRaw,mon,apply_ite,ite_mul]
lemma emb_u (u i:K):emb u i rawU=u:=by simp [emb,value,rawU,mon,apply_ite,ite_mul]
lemma emb_i (u i:K):emb u i rawI=i:=by simp [emb,value,rawI,mon,apply_ite,ite_mul]
lemma emb_mul (u i:K)(hu:u^3=2)(hi:i^2= -1)(a b:Raw):
 emb u i (rawQMul a b)=emb u i a*emb u i b:=by
 unfold emb rawQMul
 rw [←actual_raw_low_embedding u i hu hi]
 congr 1
 funext k
 unfold rawMul rawFactor
 push_cast
 apply Finset.sum_congr rfl
 intro j _
 apply Finset.sum_congr rfl
 intro l _
 by_cases H:rawIndex j l=k <;> by_cases H1:j.val%3+l.val%3≥3 <;> by_cases H2:j.val/3+l.val/3≥2 <;> simp [H,H1,H2]
lemma emb_sum {α:Type*}(u i:K)(s:Finset α)(f:α→Raw):
 emb u i (∑a∈s,f a)=∑a∈s,emb u i (f a):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [emb_zero]
 | insert a s ha ih=>simp [Finset.sum_insert ha,emb_add,ih]
#print axioms emb_mul
#print axioms emb_sum
end RR1296D4B2MasterRawSixEval

