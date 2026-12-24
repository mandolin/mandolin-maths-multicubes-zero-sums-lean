import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import RR1296D4B2OfficialFixedComputableExtract
namespace RR1296D4B2MasterModSample
open RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawSimple Multicubes
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
instance samplePrime : Fact (Nat.Prime 100049):=⟨by norm_num⟩
abbrev Sample:=ZMod 100049
def modRat (a:ℚ):Sample:=((a.num:ℤ):Sample)/(a.den:Sample)
def modRaw (a:Raw):Sample:=
 modRat (a 0)+42704*modRat (a 1)+42704^2*modRat (a 2)+
 17682*(modRat (a 3)+42704*modRat (a 4)+42704^2*modRat (a 5))
lemma modRaw_formula (a:Raw):modRaw a=∑k:Fin 6,modRat (a k)*(17682:Sample)^(k.val/3)*(42704:Sample)^(k.val%3):=by
 simp [modRaw,Fin.sum_univ_succ]
 ring
#print axioms samplePrime
end RR1296D4B2MasterModSample




