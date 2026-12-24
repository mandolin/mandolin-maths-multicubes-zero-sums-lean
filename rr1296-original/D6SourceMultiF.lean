import D6SourceMultiAlpha
import D6Tag1UpperBankDegree
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial D6LiteralTapes D6FormalActualPorts D6Tag1ActualCRT
variable {I A K:Type*}[Fintype I][DecidableEq I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port I A
def sourceF (d:I→A)(G:Fin 12→PA)(P:Fin 7→PA):Fin 34→PA:=
 crtAdd d (crtMul d G (crtMul d G G)) (fun k=>pNeg (P k))
theorem crtNeg_read (φ:A→+*K)(d:I→A){n:Nat}(a:Fin n→PA):
 crtTapePoly φ d (fun k=>pNeg (a k))= -crtTapePoly φ d a:=by
 ext k
 by_cases hk:k<n <;> simp [crtTapePoly,polyOf_coeff,coeff_neg,hk,value_neg]
theorem sourceF_read (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0)(G:Fin 12→PA)(P:Fin 7→PA):
 crtTapePoly φ d (sourceF d G P)=(crtTapePoly φ d G)^3-crtTapePoly φ d P:=by
 unfold sourceF
 rw [crtAdd_read φ d hd,crtMul_read φ d hd,crtMul_read φ d hd,crtNeg_read]
 ring
lemma actualCommonG_monic (φ:A→+*K)(d:I→A){m:Nat}(q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)(D:Fin m→Fin 10→PA)(Y:Fin m→Fin 9→PA)(raw:Fin 11→A)(tail:Fin 9→PA):
 IsMonicOfDegree (crtTapePoly φ d (actualCommonG d q j η ξ D Y (crtG0 raw) tail)) 11:=by
 rw [isMonicOfDegree_iff]
 constructor
 · apply natDegree_le_iff_coeff_eq_zero.2
   intro k hk
   unfold crtTapePoly
   rw [polyOf_coeff,dif_neg (by omega)]
 · unfold crtTapePoly actualCommonG sourceCommonG
   rw [polyOf_coeff,dif_pos (by decide : 11<12)]
   simp [crtG0,value_const]
theorem sourceF_monic (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0){m:Nat}(q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)(D:Fin m→Fin 10→PA)(Y:Fin m→Fin 9→PA)(raw:Fin 11→A)(tail:Fin 9→PA)(P:Fin 7→PA)(eps:K)
 (hP:crtTapePoly φ d P=GammaActualUpperPE.Pe eps):
 IsMonicOfDegree (crtTapePoly φ d (sourceF d (actualCommonG d q j η ξ D Y (crtG0 raw) tail) P)) 33:=by
 rw [sourceF_read φ d hd,hP]
 exact actual_f_monic_bank _ (actualCommonG_monic φ d q j η ξ D Y raw tail) eps
#print axioms sourceF_read
#print axioms sourceF_monic
end AtlasD6SourceMultiCRT