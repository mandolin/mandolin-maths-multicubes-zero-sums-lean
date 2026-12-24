import RR1296D4B2MasterFrozenRecurrence
import RR1296D4B2MasterLiteralPolys
import RR1296D4B2MasterRawSimple
namespace RR1296D4B2MasterRawWeier
open Polynomial AdjoinRoot Multicubes RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawSteps RR1296D4B2MasterRawVecProducts RR1296D4B2MasterFrozenData RR1296D4B2MasterFrozenRecurrence RR1296D4B2MasterTableContract RR1296D4B2MasterLiteralPolys RR1296D4B2MasterRawSimple
set_option maxHeartbeats 1200000
def rawScale (c:ℚ)(a:Raw):Raw:=fun k=>c*a k
lemma masterMon_bounds (j:Fin 66):(masterMon j).2≤2 ∧ (masterMon j).1+2*(masterMon j).2≤23:=by
 revert j
 decide
def weierIndex (j:Fin 66):Fin 27:=
 let a:=(masterMon j).1
 let b:=(masterMon j).2
 ⟨3*((a+b)/3)+b,by have H:=masterMon_bounds j;omega⟩
def weierRaw (r:Bool)(h:Fin 6)(j:Fin 66):Raw:=
 let a:=(masterMon j).1
 let b:=(masterMon j).2
 if (a+b)%3=h.val/2 then
  rawScale (2^((a+b)/3)) ((if r then weierX1 (weierIndex j) else weierX0 (weierIndex j)) ⟨h.val%2,by omega⟩)
 else 0
variable {K:Type*}[Field K][CharZero K]
lemma emb_scale_rat (u i:K)(c:ℚ)(v:Raw):emb u i (rawScale c v)=(c:K)*emb u i v:=by
 simp [rawScale,emb,GammaActualKxLane.value,Rat.cast_mul,mul_assoc,Finset.mul_sum]
lemma weierX0_remainder (u i:K)(hu:u^3=2)(hi:i^2= -1)(j:Fin 27)(k:Fin 2):
 (((X:K[X])^j.val)%ₘ ( X^2-C ((u^2*i/2)^2))).coeff k.val=emb u i (weierX0 j k):=by
 rw [←weierD0_literal u i hu hi]
 have H:=remainder_from_mk u i weierD0 (weierX0 j) (X^j.val) (by rw [weierX0_correct u i hu hi, map_pow])
 rw [H,pv_coeff]
lemma weierX1_remainder (u i:K)(hu:u^3=2)(hi:i^2= -1)(j:Fin 27)(k:Fin 2):
 (((X:K[X])^j.val)%ₘ ( X^2+C (u^2*i/2)*X+C ((u^2*i/2)^2))).coeff k.val=emb u i (weierX1 j k):=by
 rw [←weierD1_literal u i hu hi]
 have H:=remainder_from_mk u i weierD1 (weierX1 j) (X^j.val) (by rw [weierX1_correct u i hu hi,map_pow])
 rw [H,pv_coeff]
lemma weierRaw_eval (u i:K)(hu:u^3=2)(hi:i^2= -1)(r:Bool)(h:Fin 6)(j:Fin 66):
 emb u i (weierRaw r h j)=rrWeierstrassJet u i (if r then 3 else 2) h.val (masterMon j).1 (masterMon j).2:=by
 cases r
 all_goals
  unfold weierRaw rrWeierstrassJet
  dsimp only
 all_goals
  by_cases H:((masterMon j).1+(masterMon j).2)%3=h.val/2
  <;> simp [H,eq_comm,emb_zero,emb_scale_rat]
 · left
   rw [←weierX0_remainder u i hu hi (weierIndex j) ⟨h.val%2,by omega⟩]
   simp [weierIndex,map_pow]
 · intro h'
   exact (H h'.symm).elim
 · left
   rw [←weierX1_remainder u i hu hi (weierIndex j) ⟨h.val%2,by omega⟩]
   simp [weierIndex,map_pow]
 · intro h'
   exact (H h'.symm).elim
#print axioms weierRaw_eval
end RR1296D4B2MasterRawWeier



