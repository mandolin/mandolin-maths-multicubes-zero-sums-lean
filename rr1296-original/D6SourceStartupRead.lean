import D6SourceStartup
import D6Tag1FixedStartupFullReadback
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts GammaActualFixedBasis GammaActualKxLane GammaActualKxUnified GammaActualIntegralFixedHandoff GammaActualFixedOneReplay D6Tag1ActualBasis D6LiteralTapes D6PhysicalActualELiteral D6PhysicalQuotient D6PhysicalMovingInputs
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "PT" => Port (Fin 364) A
local notation "C0" => Cell (Fin 364) A
local notation "KP" => SourceKx (Fin 364) A
def readKxPort (d:Fin 364→A)(u i q:C0)(x:KP):PT:=toPort (sourceKxVal d u i q x.c x.e)
theorem readKxPort_value (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i q:C0)(x:KP):
 let V:=D6FormalActualPorts.value φ d
 V (readKxPort d u i q x)=(x.read φ d).ev (V (toPort u)) (V (toPort i)) (V (toPort q)):=by
 dsimp only
 rw [readKxPort,sourceKxVal_read φ d hd]
 exact kxVal_read φ d hd _ _ _ x.port
def sourceStartupH (d:Fin 364→A)(u i q eu ei:C0)(k:Fin 7):PT:=readKxPort d u i q (sourceHcoeff d u i q eu ei k.val)
def sourceStartupG (d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PT)(k:Fin 28):PT:=readKxPort d u i q (sourceStartupDV d u i q eu ei a (6+k.val))
def sourceStartupE (d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PT)(k:Fin 34):PT:=
 literalStartupErr34 (fun j:Fin 6=>toPort (sourceStartupDV d u i q eu ei a j.val).e) k
theorem sourceStartup_ports_read (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(up ip qp eup eip:C0)(a:Fin 24→PT)
 (s t w:K)
 (hu:(D6FormalActualPorts.value φ d (toPort up))^3=2+D6FormalActualPorts.value φ d (toPort qp)*D6FormalActualPorts.value φ d (toPort eup))
 (hi:(D6FormalActualPorts.value φ d (toPort ip))^2= -1+D6FormalActualPorts.value φ d (toPort qp)*D6FormalActualPorts.value φ d (toPort eip))
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:D6FormalActualPorts.value φ d (toPort qp)≠0):
 let V:=D6FormalActualPorts.value φ d
 let u:=V (toPort up)
 let i:=V (toPort ip)
 let q:=V (toPort qp)
 let eu:=V (toPort eup)
 let ei:=V (toPort eip)
 let H:=prodH D6PhysicalTag1.tag1 u i
 let N:=normP D6Tag1G8.ab (fixedStart u i sourceBasis (V∘a))
 pol φ d (sourceStartupH d up ip qp eup eip)=H ∧
 pol φ d (sourceStartupG d up ip qp eup eip a)=actualCut N 34 /ₘ H ∧
 pol φ d (sourceStartupE d up ip qp eup eip a)=∑ k∈Finset.range 6,C (((actualDV (hExpr D6PhysicalTag1.tag1) 6
   (actualTake (nExpr D6Tag1G8.ab sourceBasis (V∘a)) 34) 28 k).replay u i q eu ei).e)*X^k:=by
 let V:=D6FormalActualPorts.value φ d
 let u:=V (toPort up)
 let i:=V (toPort ip)
 let q:=V (toPort qp)
 let eu:=V (toPort eup)
 let ei:=V (toPort eip)
 let H:=prodH D6PhysicalTag1.tag1 u i
 let N:=normP D6Tag1G8.ab (fixedStart u i sourceBasis (V∘a))
 let D:=sourceHcoeff d up ip qp eup eip
 let S:=sourceNcoeff d up ip qp eup eip a
 let F:=fun x:KP=>V (readKxPort d up ip qp x)
 have hH (k:Nat):F (D k)=H.coeff k:=by
   unfold F D H V
   rw [readKxPort_value φ d hd,sourceHcoeff_read φ d hd up ip qp eup eip s t w hu hi hs ht hw hw1 hq,actual_all_replayed_at_q _ _ _ _ _ hu hi]
   exact (eval_h_actual D6PhysicalTag1.tag1 u i q).1 k
 have hN (k:Nat):F (S k)=N.coeff k:=by
   unfold F S N V
   rw [readKxPort_value φ d hd,sourceNcoeff_read φ d hd up ip qp eup eip a s t w hu hi hs ht hw hw1 hq,actual_all_replayed_at_q _ _ _ _ _ hu hi]
   exact (eval_norm_actual D6Tag1G8.ab sourceBasis (V∘a) u i q).1 k
 have hsub (x y:KP):F (sourceKxSub d x y)=F x-F y:=by
   simp only [F,V,readKxPort_value φ d hd,sourceKxSub_read φ d hd,Pair.ev,plus,GammaActualKxLane.neg,GammaActualKxLane.value_add,GammaActualKxLane.value_neg]
   ring
 have hmul (x y:KP):F (sourceKxMul d up ip qp eup eip y x)=F x*F y:=by
   simp only [F,V,readKxPort_value φ d hd,sourceKxMul_read φ d hd]
   rw [actual_times_pair _ _ _ _ _ hu hi,mul_comm]
 have hHsize:=prodH_sized D6PhysicalTag1.tag1 u i
 have hHs : H.Monic ∧ H.natDegree=6:=⟨hHsize.1,hHsize.2.trans (by decide)⟩
 have hg:=startupG28_read (sourceKxSub d) (fun x y=>sourceKxMul d up ip qp eup eip y x) F hsub hmul D S H hHs.1 hHs.2 hH
 refine ⟨?_,?_,?_⟩
 · change pol φ d (sourceStartupH d up ip qp eup eip)=H
   ext k
   rw [pol,polyOf_coeff]
   by_cases hk:k<7
   · rw [dif_pos hk]
     exact hH k
   · rw [dif_neg hk]
     symm
     exact coeff_eq_zero_of_natDegree_lt (by have := hHs.2;omega : H.natDegree<k)
 · change pol φ d (sourceStartupG d up ip qp eup eip a)=actualCut N 34 /ₘ H
   have Hcut:pref (F∘S) 34=actualCut N 34:=by
     ext k;rw [pref_coeff,actualCut_coeff]
     simp [hN,Function.comp_def]
   rw [←Hcut,←hg]
   ext k
   rw [pol,polyOf_coeff,pref_coeff]
   by_cases hk:k<28 <;> simp [hk,F,V,sourceStartupG,sourceStartupDV,sourceKxDV,D,S]
 · change pol φ d (sourceStartupE d up ip qp eup eip a)=_
   apply literalStartupErr34_read
   intro k
   have h:=sourceStartupDV_low_read φ d hd up ip qp eup eip a s t w hu hi hs ht hw hw1 hq k.val k.isLt
   exact congrArg Pair.e h
#print axioms sourceStartup_ports_read
end AtlasD6SourceCell