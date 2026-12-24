import D6SourceMultiCommonG
import D6SourceWindowRem
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceExactAudit AtlasD6MultiUpper D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts Polynomial
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port I A
lemma crtPadded_read (φ:A→+*K)(d:I→A){n:Nat}(a:Fin n→PA)(k:Nat):
 value φ d (padded (List.ofFn a) k)=(crtTapePoly φ d a).coeff k:=by
 unfold crtTapePoly
 rw [polyOf_coeff]
 unfold padded
 by_cases h:k<n
 · simp [h,List.getElem?_eq_getElem]
 · simp [h,value_const,List.getElem?_eq_none]
def sourceCommonC (d:I→A)(D:Fin 10→PA)(Y:Fin 9→PA)(g0:Fin 12→PA)(k:Fin 9):PA:=
 sourceWindowRem d (padded (List.ofFn D)) 9 (fun j=>pSub d (padded (List.ofFn Y) j) (padded (List.ofFn g0) j)) 3 k.val
theorem sourceCommonC_read (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0)(D:Fin 10→PA)(Y:Fin 9→PA)(g0:Fin 12→PA)
 (hm:(crtTapePoly φ d D).Monic)(hn:(crtTapePoly φ d D).natDegree=9)
 (h12:(crtTapePoly φ d Y-crtTapePoly φ d g0).degree<(12:WithBot Nat)):
 crtTapePoly φ d (sourceCommonC d D Y g0)=(crtTapePoly φ d Y-crtTapePoly φ d g0)%ₘ(crtTapePoly φ d D):=by
 ext j
 by_cases hj:j<9
 · unfold crtTapePoly
   rw [polyOf_coeff,dif_pos hj]
   change value φ d (sourceCommonC d D Y g0 ⟨j,hj⟩)=_
   unfold sourceCommonC
   rw [←rem_source_exact_low d _ _ 9 3 j hj]
   exact physical_rem_value φ d hd _ _ _ _ 9 3 (crtPadded_read φ d D)
    (by intro k; rw [value_pSub φ d hd,crtPadded_read,crtPadded_read,coeff_sub]) hm hn h12 _
 · have hdeg:((crtTapePoly φ d Y-crtTapePoly φ d g0)%ₘ(crtTapePoly φ d D)).degree<(j:WithBot Nat):=by
     have h:=degree_modByMonic_lt (crtTapePoly φ d Y-crtTapePoly φ d g0) hm
     rw [degree_eq_natDegree hm.ne_zero,hn] at h
     exact h.trans_le (by exact_mod_cast Nat.le_of_not_lt hj)
   unfold crtTapePoly
   rw [polyOf_coeff,dif_neg hj]
   symm
   exact coeff_eq_zero_of_degree_lt hdeg
#print axioms sourceCommonC_read
end AtlasD6SourceMultiCRT