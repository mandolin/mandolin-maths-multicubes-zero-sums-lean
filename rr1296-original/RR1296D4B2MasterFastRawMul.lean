import RR1296D4B2MasterRawSixEval
namespace RR1296D4B2MasterFastRawMul
open GammaActualKxLane RR1296D4B2MasterRawSixEval
def mul3 (a b:Fin 3→ℚ):Fin 3→ℚ:=![
 a 0*b 0+2*(a 1*b 2+a 2*b 1),
 a 0*b 1+a 1*b 0+2*a 2*b 2,
 a 0*b 2+a 1*b 1+a 2*b 0]
def lo (a:Raw):Fin 3→ℚ:=![a 0,a 1,a 2]
def hi (a:Raw):Fin 3→ℚ:=![a 3,a 4,a 5]
def fastMul (a b:Raw):Raw:=
 let r:=mul3 (lo a) (lo b)-mul3 (hi a) (hi b)
 let s:=mul3 (lo a) (hi b)+mul3 (hi a) (lo b)
 ![r 0,r 1,r 2,s 0,s 1,s 2]
set_option maxHeartbeats 1500000
lemma fastMul_raw (a b:Raw):fastMul a b=rawQMul a b:=by
 funext k
 fin_cases k <;>
 simp [fastMul,mul3,lo,hi,rawQMul,rawMul,rawIndex,rawFactor,Fin.sum_univ_succ] <;> ring
#print axioms fastMul_raw
end RR1296D4B2MasterFastRawMul
