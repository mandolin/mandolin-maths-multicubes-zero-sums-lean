import D6SourceMultiCommonW
import D6SourceMultiCommonC
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6MultiUpper Polynomial AdjoinRoot D6FormalActualPorts
variable {I A K:Type*}[Fintype I][DecidableEq I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port I A
lemma crtTape_degree (φ:A→+*K)(d:I→A){n:Nat}(t:Fin n→PA): (crtTapePoly φ d t).degree<(n:WithBot Nat):=by
 rw [degree_lt_iff_coeff_zero]
 intro j hj
 unfold crtTapePoly
 rw [D6LiteralTapes.polyOf_coeff,dif_neg (by omega)]
lemma crtC_degree (φ:A→+*K)(d:I→A)(y:Fin 9→PA)(g:Fin 12→PA):
 (crtTapePoly φ d y-crtTapePoly φ d g).degree<(12:WithBot Nat):=by
 change (crtTapePoly φ d y-crtTapePoly φ d g).degree < ((12:Nat):WithBot Nat)
 rw [degree_lt_iff_coeff_zero]
 intro j hj
 rw [coeff_sub]
 have hy := crtTape_degree φ d y
 have hg := crtTape_degree φ d g
 rw [degree_lt_iff_coeff_zero] at hy hg
 rw [hy j (by omega),hg j hj,sub_zero]
noncomputable def actualCommonG (d:I→A){m:Nat}(q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)(D:Fin m→Fin 10→PA)(Y:Fin m→Fin 9→PA)(g0:Fin 12→PA)(tail:Fin 9→PA):Fin 12→PA:=
 sourceCommonG d q (fun i=>(sharedInv d q j η ξ i).1) (fun i=>sourceCommonC d (D i) (Y i) g0) g0 tail
noncomputable def actualCommonW (d:I→A){m:Nat}(q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)(D:Fin m→Fin 10→PA)(Y:Fin m→Fin 9→PA)(g0:Fin 12→PA)(tail:Fin 9→PA)(i:Fin m):Fin 9→PA:=
 sourceCommonW d q (fun i=>(sharedInv d q j η ξ i).1) (fun i=>(sharedInv d q j η ξ i).2) (fun i=>sourceCommonC d (D i) (Y i) g0) tail i
theorem actualCommonCRT_read (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0){m:Nat}(q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)
 (hroot:∀i,d (j i)=η i*qOut q i+ξ i*q i)
 (D:Fin m→Fin 10→PA)(Y:Fin m→Fin 9→PA)(g0:Fin 12→PA)(tail:Fin 9→PA)
 (hm:∀i,(crtTapePoly φ d (D i)).Monic)(hn:∀i,(crtTapePoly φ d (D i)).natDegree=9)(i:Fin m):
 let F:=crtTapePoly φ d (D i)
 mk F (crtTapePoly φ d (actualCommonG d q j η ξ D Y g0 tail))=
 mk F (crtTapePoly φ d (Y i))+of F (φ (q i))*mk F (crtTapePoly φ d (actualCommonW d q j η ξ D Y g0 tail i)):=by
 dsimp only
 unfold actualCommonG actualCommonW
 rw [sourceCommonG_read φ d hd,sourceCommonW_read φ d hd]
 have hc:(fun i=>crtTapePoly φ d (sourceCommonC d (D i) (Y i) g0))=cRem (fun i=>crtTapePoly φ d (D i)) (fun i=>crtTapePoly φ d (Y i)) (crtTapePoly φ d g0):=by
   funext j
   exact sourceCommonC_read φ d hd (D j) (Y j) g0 (hm j) (hn j) (crtC_degree φ d (Y j) g0)
 rw [hc]
 exact sharedInv_CRT φ d hd q j η ξ hroot (fun i=>crtTapePoly φ d (D i)) (fun i=>crtTapePoly φ d (Y i)) (crtTapePoly φ d g0) (crtTapePoly φ d tail) i
#print axioms actualCommonCRT_read
end AtlasD6SourceMultiCRT