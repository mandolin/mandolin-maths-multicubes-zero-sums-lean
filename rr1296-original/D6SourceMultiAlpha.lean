import D6SourceMultiEfRem
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceExactAudit AtlasD6MultiUpper D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts Polynomial
variable {I A K:Type*}[Fintype I][DecidableEq I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port I A
def sourceAlpha (d:I→A)(q:A)(D:Fin 10→PA)(P:Fin 33→PA)(T:Fin 9→PA)(k:Fin 33):PA:=
 if h:k.val<9 then pAdd d (pSub d (P k) (sourceWindowRem d (padded (List.ofFn D)) 9 (padded (List.ofFn P)) 24 k.val)) (pMul (T ⟨k.val,h⟩) (pConst q)) else P k
theorem sourceAlpha_read (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0)(q:A)(D:Fin 10→PA)(P:Fin 33→PA)(T:Fin 9→PA)
 (hm:(crtTapePoly φ d D).Monic)(hn:(crtTapePoly φ d D).natDegree=9):
 crtTapePoly φ d (sourceAlpha d q D P T)=
 crtTapePoly φ d P-crtTapePoly φ d P%ₘcrtTapePoly φ d D+C (φ q)*crtTapePoly φ d T:=by
 have hdeg: (crtTapePoly φ d P%ₘcrtTapePoly φ d D).degree < ((9:Nat):WithBot Nat):=by
   have h:=degree_modByMonic_lt (crtTapePoly φ d P) hm
   rw [degree_eq_natDegree hm.ne_zero,hn] at h
   exact h
 ext j
 rw [coeff_add,coeff_sub,coeff_C_mul]
 by_cases hj:j<9
 · have hj33:j<33:=by omega
   rw [crtTapePoly,polyOf_coeff,dif_pos hj33]
   change value φ d (sourceAlpha d q D P T ⟨j,hj33⟩)=_
   unfold sourceAlpha
   simp only [dif_pos hj]
   rw [value_add φ d _ _ hd,value_pSub φ d hd,value_mul,value_const,←rem_source_exact_low d _ _ 9 24 j hj]
   have hr:=physical_rem_value φ d hd _ _ _ _ 9 24 (crtPadded_read φ d D) (crtPadded_read φ d P) hm hn (crtTape_degree φ d P) j
   rw [hr]
   simp [crtTapePoly,polyOf_coeff,hj,hj33,mul_comm]
 · have hz:=coeff_eq_zero_of_degree_lt (hdeg.trans_le (by exact_mod_cast Nat.le_of_not_lt hj))
   rw [hz]
   simp only [crtTapePoly,polyOf_coeff,dif_neg hj,mul_zero,sub_zero,add_zero]
   by_cases hj33:j<33 <;> simp [hj33,hj,sourceAlpha]
#print axioms sourceAlpha_read
end AtlasD6SourceMultiCRT