import RR1296D4B2MasterFastRawMul
namespace RR1296D4B2ActualFixedRawAdj
open GammaActualKxLane RR1296D4B2MasterRawSixEval RR1296D4B2MasterFastRawMul
set_option maxHeartbeats 2500000
def sourceBar (a:Raw):Raw:=![
 a 0^2-a 3^2-2*(a 1*a 2-a 4*a 5),
 2*(a 2^2-a 5^2)-(a 0*a 1-a 3*a 4),
 a 1^2-a 4^2-(a 0*a 2-a 3*a 5),
 2*a 0*a 3-2*(a 1*a 5+a 4*a 2),
 4*a 2*a 5-(a 0*a 4+a 3*a 1),
 2*a 1*a 4-(a 0*a 5+a 3*a 2)]
def sourceT (a:Raw):Raw:=fastMul a (sourceBar a)
def sourceN (a:Raw):ℚ:=(sourceT a 0)^2+(sourceT a 3)^2
def sourceConj (a:Raw):Raw:=![sourceT a 0,0,0,-sourceT a 3,0,0]
def sourceAdj (a:Raw):Raw:=fastMul (sourceBar a) (sourceConj a)
lemma sourceT_mask (a:Raw):sourceT a=![sourceT a 0,0,0,sourceT a 3,0,0]:=by
 funext k
 fin_cases k <;> simp [sourceT,sourceBar,fastMul,mul3,lo,hi] <;> ring
lemma fastMul_assoc (a b c:Raw):fastMul a (fastMul b c)=fastMul (fastMul a b) c:=by
 funext k
 fin_cases k <;> simp [fastMul,mul3,lo,hi] <;> ring
lemma sourceAdj_raw (a:Raw):fastMul a (sourceAdj a)=ratRaw (sourceN a):=by
 unfold sourceAdj
 rw [fastMul_assoc]
 change fastMul (sourceT a) (sourceConj a)=_
 conv_lhs => arg 1;rw [sourceT_mask a]
 funext k
 fin_cases k <;> simp [sourceConj,sourceN,ratRaw,fastMul,mul3,lo,hi] <;> ring
variable {K:Type*}[Field K][CharZero K]
lemma sourceAdj_identity (u i:K)(hu:u^3=2)(hi:i^2= -1)(a:Raw):
 emb u i a*emb u i (sourceAdj a)=(sourceN a:K):=by
 unfold sourceAdj
 rw [fastMul_raw,emb_mul u i hu hi,←mul_assoc,←emb_mul u i hu hi,←fastMul_raw]
 change emb u i (sourceT a)*emb u i (sourceConj a)=_
 rw [sourceT_mask a]
 simp [sourceConj,sourceN,emb,value,mon,Fin.sum_univ_succ,Rat.cast_add,Rat.cast_pow,Rat.cast_neg]
 linear_combination -((sourceT a 3:ℚ):K)^2*hi
lemma sourceAdj_inverse (u i:K)(hu:u^3=2)(hi:i^2= -1)(a:Raw)(hn:(sourceN a:K)≠0):
 emb u i (sourceAdj a)/(sourceN a:K)=(emb u i a)⁻¹:=by
 have H:=sourceAdj_identity u i hu hi a
 have ha:emb u i a≠0:=by intro h;rw [h,zero_mul] at H;exact hn H.symm
 field_simp [ha,hn]
 linear_combination H
#print axioms sourceT_mask
#print axioms sourceAdj_identity
#print axioms sourceAdj_inverse
end RR1296D4B2ActualFixedRawAdj


