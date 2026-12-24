import RR1296D4B2MasterFastRawMul
import PinnedD3ShapeExtract
namespace RR1296D4B2MasterRawSimple
open RR1296D4B2MasterRawSixEval RR1296D4B2MasterFastRawMul Multicubes
def rPow (a:Raw):Nat→Raw
 | 0 =>ratRaw 1
 | n+1 =>fastMul a (rPow a n)
def masterMon (j:Fin 66):Nat×Nat:=(rrMonomials 23).getD j.val (0,0)
def rawSimple (g h a b:Nat):Raw:=
 if g=0 then if a=h then rPow (fastMul (ratRaw (-1/2)) rawU) b else 0
 else if g=1 then if 23-a-2*b=h then rPow (fastMul (ratRaw (1/2)) rawU) b else 0
 else if g=4 then if b=h then ratRaw ((-1:ℚ)^a) else 0
 else if g=5 then if b=h/2 then
   if a%3=h%2 then ratRaw 1 else if a%3=2 then ratRaw (-1) else 0
  else 0
 else if g=8 then if b=h then ratRaw 1 else 0
 else 0
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1000000
lemma rPow_eval (u i:K)(hu:u^3=2)(hi:i^2= -1)(a:Raw)(n:Nat):
 emb u i (rPow a n)=(emb u i a)^n:=by
 induction n with
 | zero =>simp [rPow,emb_rat]
 | succ n ih =>rw [rPow,fastMul_raw,emb_mul u i hu hi,ih,pow_succ];ring
lemma rawSimple_eval (u i:K)(hu:u^3=2)(hi:i^2= -1)(g h a b:Nat):
 emb u i (rawSimple g h a b)=rrSimpleJet u g h a b:=by
 unfold rawSimple rrSimpleJet
 split_ifs <;> simp [emb_zero,emb_rat,rPow_eval u i hu hi,fastMul_raw,emb_mul u i hu hi,emb_u,div_eq_mul_inv] <;> ring
#print axioms rawSimple_eval
end RR1296D4B2MasterRawSimple


