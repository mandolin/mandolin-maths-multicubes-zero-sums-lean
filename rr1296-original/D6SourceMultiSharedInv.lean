import D6MultiCommonCRT
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6MultiUpper Polynomial AdjoinRoot D6FormalActualPorts GammaActualUpperCRT
variable {I A K:Type*}[Fintype I][DecidableEq I][CommRing A][Nontrivial A][Field K][CharZero K] {m:Nat}
local notation "PA" => Port I A
def qOut (q:Fin m→A)(i:Fin m):A:=∏j∈Finset.univ.erase i,q j
def sharedInv (d:I→A)(q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)(i:Fin m):PA×PA:=
 physInv d (j i) (pConst (qOut q i)) (η i) (ξ i)
theorem sharedInv_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)
 (q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)(i:Fin m)
 (hroot:d (j i)=η i*qOut q i+ξ i*q i):
 Qi (φ∘q) i*value φ d (sharedInv d q j η ξ i).1=1+φ (q i)*value φ d (sharedInv d q j η ξ i).2:=by
 have h:=physical_session_inverse φ d hd (j i) (pConst (qOut q i)) (q i) (η i) (ξ i) hroot
 have hQ:value φ d (pConst (qOut q i))=Qi (φ∘q) i:=by simp [value_const,qOut,Qi,map_prod,Function.comp_def]
 rw [hQ] at h
 unfold sharedInv
 rw [mul_comm]
 exact h
theorem sharedInv_CRT (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)
 (q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)
 (hroot:∀i,d (j i)=η i*qOut q i+ξ i*q i)
 (D Y:Fin m→K[X])(g0 tail:K[X])(i:Fin m):
 let h:=fun i=>value φ d (sharedInv d q j η ξ i).1
 let t:=fun i=>value φ d (sharedInv d q j η ξ i).2
 let c:=cRem D Y g0
 mk (D i) (commonG (φ∘q) h c g0 tail)=mk (D i) (Y i)+of (D i) (φ (q i))*mk (D i) (commonW (φ∘q) h t c tail i):=by
 exact common_G_congr _ _ _ D Y g0 tail i (sharedInv_read φ d hd q j η ξ i (hroot i))
#print axioms sharedInv_CRT
end AtlasD6SourceMultiCRT