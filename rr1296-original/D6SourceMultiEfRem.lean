import D6SourceMultiEf
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceExactAudit AtlasD6MultiUpper D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts Polynomial
variable {I A K:Type*}[Fintype I][DecidableEq I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port I A
def sourceEf (d:I→A)(q:A)(D:Fin 10→PA)(Y W E:Fin 9→PA)(k:Fin 9):PA:=
 sourceWindowRem d (padded (List.ofFn D)) 9 (padded (List.ofFn (crtAdd d E (sourceCubeErr d q Y W)))) 16 k.val
theorem crtRem25_read (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0)(D:Fin 10→PA)(T:Fin 25→PA)
 (hm:(crtTapePoly φ d D).Monic)(hn:(crtTapePoly φ d D).natDegree=9):
 crtTapePoly φ d (fun k:Fin 9=>sourceWindowRem d (padded (List.ofFn D)) 9 (padded (List.ofFn T)) 16 k.val)
 =crtTapePoly φ d T%ₘcrtTapePoly φ d D:=by
 ext j
 by_cases hj:j<9
 · unfold crtTapePoly
   rw [polyOf_coeff,dif_pos hj]
   change value φ d (sourceWindowRem d (padded (List.ofFn D)) 9 (padded (List.ofFn T)) 16 j)=_
   rw [←rem_source_exact_low d _ _ 9 16 j hj]
   exact physical_rem_value φ d hd _ _ _ _ 9 16 (crtPadded_read φ d D) (crtPadded_read φ d T) hm hn (crtTape_degree φ d T) _
 · have hdeg:=degree_modByMonic_lt (crtTapePoly φ d T) hm
   rw [degree_eq_natDegree hm.ne_zero,hn] at hdeg
   unfold crtTapePoly
   rw [polyOf_coeff,dif_neg hj]
   symm
   exact coeff_eq_zero_of_degree_lt (hdeg.trans_le (by exact_mod_cast Nat.le_of_not_lt hj))
theorem sourceEf_read (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0)(q:A)(D:Fin 10→PA)(Y W E:Fin 9→PA)
 (hm:(crtTapePoly φ d D).Monic)(hn:(crtTapePoly φ d D).natDegree=9):
 crtTapePoly φ d (sourceEf d q D Y W E)=
 (crtTapePoly φ d E+GammaActualLowerTerminal.cubeErr (crtTapePoly φ d Y) (crtTapePoly φ d W) (C (φ q)))%ₘcrtTapePoly φ d D:=by
 unfold sourceEf
 rw [crtRem25_read φ d hd D _ hm hn,crtAdd_read φ d hd,sourceCubeErr_read φ d hd]
#print axioms sourceEf_read
end AtlasD6SourceMultiCRT