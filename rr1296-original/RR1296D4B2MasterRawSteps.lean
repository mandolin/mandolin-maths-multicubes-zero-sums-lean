import RR1296D4B2MasterRawSixEval
import Mathlib.RingTheory.AdjoinRoot
namespace RR1296D4B2MasterRawSteps
open Polynomial AdjoinRoot RR1296D4B2MasterRawSixEval
abbrev RV (d:Nat):=Fin d→Raw
def step2 (D v:RV 2):RV 2:=![-rawQMul (v 1) (D 0),v 0-rawQMul (v 1) (D 1)]
def step4 (D v:RV 4):RV 4:=![-rawQMul (v 3) (D 0),v 0-rawQMul (v 3) (D 1),v 1-rawQMul (v 3) (D 2),v 2-rawQMul (v 3) (D 3)]
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1200000
noncomputable def pv {d:Nat}(u i:K)(v:RV d):K[X]:=∑ j:Fin d,C (emb u i (v j))*X^j.val
noncomputable def monicD {d:Nat}(u i:K)(D:RV d):K[X]:= X^d+pv u i D
lemma step2_poly (u i:K)(hu:u^3=2)(hi:i^2= -1)(D v:RV 2):
 pv u i (step2 D v)=X*pv u i v-C (emb u i (v 1))*monicD u i D:=by
 simp [pv,monicD,step2,Fin.sum_univ_succ,emb_neg,emb_sub,emb_mul u i hu hi,map_mul,map_sub,map_neg]
 ring
lemma step4_poly (u i:K)(hu:u^3=2)(hi:i^2= -1)(D v:RV 4):
 pv u i (step4 D v)=X*pv u i v-C (emb u i (v 3))*monicD u i D:=by
 simp [pv,monicD,step4,Fin.sum_univ_succ,emb_neg,emb_sub,emb_mul u i hu hi,map_mul,map_sub,map_neg]
 ring
lemma step2_mk (u i:K)(hu:u^3=2)(hi:i^2= -1)(D v:RV 2):
 mk (monicD u i D) (pv u i (step2 D v))=mk (monicD u i D) X*mk (monicD u i D) (pv u i v):=by
 rw [step2_poly u i hu hi D v,map_sub,map_mul,map_mul,mk_self,mul_zero,sub_zero]
lemma step4_mk (u i:K)(hu:u^3=2)(hi:i^2= -1)(D v:RV 4):
 mk (monicD u i D) (pv u i (step4 D v))=mk (monicD u i D) X*mk (monicD u i D) (pv u i v):=by
 rw [step4_poly u i hu hi D v,map_sub,map_mul,map_mul,mk_self,mul_zero,sub_zero]
#print axioms step2_mk
#print axioms step4_mk
end RR1296D4B2MasterRawSteps
