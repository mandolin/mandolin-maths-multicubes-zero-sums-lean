import D6SourceMultiActualClear
import D6SourceMultiCRTJoined
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial D6FormalActualPorts D6Tag1ActualCRT D6Tag1InputBridge
variable {I A K:Type*}[Fintype I][DecidableEq I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port I A
noncomputable def actualCommonUpper (eps:A){m:Nat}(sg:Fin m→Bool)(wt:Fin m→Nat)
 (φ:A→+*K)(d:I→A)(rawPhi:Fin 33→A)(hd:∀j,φ (d j)≠0)
 (q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)(D:Fin m→Fin 10→PA)(Y E:Fin m→Fin 9→PA)
 (raw:Fin 11→A)(tail:Fin 9→PA)(P:Fin 7→PA)(α0:Fin m→Fin 33→PA)(aTail:Fin m→Fin 9→PA)
 (hp:crtTapePoly φ d P=GammaActualUpperPE.Pe (φ eps)):ActualMultiPhysical I A m:=
 let G:=actualCommonG d q j η ξ D Y (crtG0 raw) tail
 let W:=actualCommonW d q j η ξ D Y (crtG0 raw) tail
 let F:=sourceF d G P
 let Ef:=fun i=>sourceEf d (q i) (D i) (Y i) (W i) (E i)
 let α:=fun i=>sourceAlpha d (q i) (D i) (α0 i) (aTail i)
 actualMultiUpperTape eps sg wt d rawPhi (fun i=>pConst (q i)) D F Ef α aTail G
   (sourceF_monic φ d hd q j η ξ D Y raw tail P (φ eps) hp).natDegree_eq
theorem actualCommonUpper_identity (eps:A){m:Nat}(i0:Fin m)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (φ:A→+*K)(d:I→A)(rawPhi:Fin 33→A)(hd:∀j,φ (d j)≠0)
 (q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)(D:Fin m→Fin 10→PA)(Y E:Fin m→Fin 9→PA)
 (raw:Fin 11→A)(tail:Fin 9→PA)(P:Fin 7→PA)(α0:Fin m→Fin 33→PA)(aTail:Fin m→Fin 9→PA)
 (hp:crtTapePoly φ d P=GammaActualUpperPE.Pe (φ eps))
 (hr:∀i,d (j i)=η i*qOut q i+ξ i*q i)
 (hm:∀i,(crtTapePoly φ d (D i)).Monic)(hn:∀i,(crtTapePoly φ d (D i)).natDegree=9)
 (hy:∀i,((crtTapePoly φ d (Y i))^3-crtTapePoly φ d P)%ₘcrtTapePoly φ d (D i)=C (φ (q i))*crtTapePoly φ d (E i))
 (heps:(φ eps)^6=1):
 let o:=actualCommonUpper eps sg wt φ d rawPhi hd q j η ξ D Y E raw tail P α0 aTail hp
 4*value φ d o.Z^3-value φ d o.S^6+value φ d o.H^6=(∏i,value φ d (o.N i)^wt i)*value φ d o.E:=by
 let G:=actualCommonG d q j η ξ D Y (crtG0 raw) tail
 let W:=actualCommonW d q j η ξ D Y (crtG0 raw) tail
 let F:=sourceF d G P
 let Ef:=fun i=>sourceEf d (q i) (D i) (Y i) (W i) (E i)
 let α:=fun i=>sourceAlpha d (q i) (D i) (α0 i) (aTail i)
 have hf:=sourceF_monic φ d hd q j η ξ D Y raw tail P (φ eps) hp
 apply actualMultiUpper_identity eps i0 sg wt φ d rawPhi hd _ D F Ef α aTail G hm hn hf.monic hf.natDegree_eq
 · intro i; exact (general_bank_poly_deg φ d (α i)).trans_lt (by decide)
 · intro i
   rw [value_const]
   exact sourceMultiF_rem φ d hd q j η ξ hr D Y E (crtG0 raw) tail P hm hn i (hy i)
 · intro i
   rw [value_const]
   exact sourceAlpha_rem φ d hd (q i) (D i) (α0 i) (aTail i) (hm i) (hn i)
 · exact heps
 · rw [sourceF_read φ d hd,hp]
#print axioms actualCommonUpper_identity
end AtlasD6SourceMultiCRT
