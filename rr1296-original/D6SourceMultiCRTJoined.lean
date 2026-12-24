import D6SourceMultiF
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial AdjoinRoot D6FormalActualPorts
variable {I A K:Type*}[Fintype I][DecidableEq I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port I A
theorem sourceAlpha_rem (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0)(q:A)(D:Fin 10→PA)(P:Fin 33→PA)(T:Fin 9→PA)
 (hm:(crtTapePoly φ d D).Monic)(hn:(crtTapePoly φ d D).natDegree=9):
 crtTapePoly φ d (sourceAlpha d q D P T)%ₘcrtTapePoly φ d D=C (φ q)*crtTapePoly φ d T:=by
 rw [sourceAlpha_read φ d hd q D P T hm hn,GammaActualUpperCRT.base_alpha_remainder _ _ _ hm]
 rw [(modByMonic_eq_self_iff hm).2]
 rw [degree_eq_natDegree hm.ne_zero,hn]
 exact crtTape_degree φ d T
theorem sourceMultiF_rem (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0){m:Nat}(q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)
 (hroot:∀i,d (j i)=η i*qOut q i+ξ i*q i)
 (D:Fin m→Fin 10→PA)(Y E:Fin m→Fin 9→PA)(g0:Fin 12→PA)(tail:Fin 9→PA)(Pe:Fin 7→PA)
 (hm:∀i,(crtTapePoly φ d (D i)).Monic)(hn:∀i,(crtTapePoly φ d (D i)).natDegree=9)
 (i:Fin m)
 (hY:((crtTapePoly φ d (Y i))^3-crtTapePoly φ d Pe)%ₘcrtTapePoly φ d (D i)=C (φ (q i))*crtTapePoly φ d (E i)):
 let G:=actualCommonG d q j η ξ D Y g0 tail
 let W:=actualCommonW d q j η ξ D Y g0 tail i
 crtTapePoly φ d (sourceF d G Pe)%ₘcrtTapePoly φ d (D i)=
 C (φ (q i))*crtTapePoly φ d (sourceEf d (q i) (D i) (Y i) W (E i)):=by
 dsimp only
 rw [sourceF_read φ d hd,sourceEf_read φ d hd _ _ _ _ _ (hm i) (hn i)]
 have hG:=actualCommonCRT_read φ d hd q j η ξ hroot D Y g0 tail hm hn i
 dsimp only at hG
 rw [GammaActualUpperCRT.actual_f_remainder _ _ _ _ _ _ (hm i) _ hG hY]
 congr 2 <;> unfold GammaActualUpperCRT.cubeHigh GammaActualLowerTerminal.cubeErr <;> ring
#print axioms sourceAlpha_rem
#print axioms sourceMultiF_rem
end AtlasD6SourceMultiCRT