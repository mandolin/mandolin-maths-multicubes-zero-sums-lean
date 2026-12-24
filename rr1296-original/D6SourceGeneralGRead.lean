import D6SourceGeneralDVRead
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6FormalActualPorts GammaActualKxLane GammaActualKxUnified GammaActualAllFixedNat GammaActualIntegralFixedHandoff GammaActualFixedBasis D6LiteralTapes
open D6Tag1FixedDV D6PhysicalQuotient D6PhysicalMovingInputs GammaActualFixedOneReplay D6PhysicalActualELiteral
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell (Fin 364) A
local notation "PA" => Port (Fin 364) A
local notation "KP" => SourceKx (Fin 364) A
lemma sourceGeneralStartupG_quot (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(r:Nat)(T:LabelBasis r)(a:Fin 24→PA)(x:Tag)
 (hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort ei)):
 let V:=D6FormalActualPorts.value φ d
 let U:=V (toPort u)
 let I0:=V (toPort i)
 let H:=prodH x U I0
 let N:=normP (generalAB r) (fixedStart U I0 (generalBasis r T) (V∘a))
 pol φ d (sourceGeneralStartupG x.dH r (tagExp x) T d u i q eu ei a)=actualCut N (x.dH+28)/ₘ H:=by
 let V:=D6FormalActualPorts.value φ d
 let U:=V (toPort u)
 let I0:=V (toPort i)
 let Q:=V (toPort q)
 let H:=prodH x U I0
 let N:=normP (generalAB r) (fixedStart U I0 (generalBasis r T) (V∘a))
 let D:=sourceGeneralHcoeff (tagExp x) d u i q eu ei
 let S:=sourceGeneralNcoeff r T d u i q eu ei a
 let F:=fun z:KP=>V (readKxPort d u i q z)
 have hD:∀ k,F (D k)=H.coeff k:=by
   intro k
   simp only [F,V,D,readKxPort_value φ d hd]
   rw [sourceGeneralHcoeff_eval φ d u i q eu ei _ (fun p=>p.ev U I0 Q) (scalarPair_ev U I0 Q 0),sourceHGeneral_old_ev φ d hd u i q eu ei x hu hi]
 have hS:∀ k,F (S k)=N.coeff k:=by
   intro k
   simp only [F,V,S,readKxPort_value φ d hd]
   rw [sourceGeneralNcoeff_eval φ d u i q eu ei r T a (fun p=>p.ev U I0 Q) (scalarPair_ev U I0 Q 0),sourceNormGeneral_old_ev φ d hd r T u i q eu ei a hu hi]
 have hsub (y z:KP):F (sourceKxSub d y z)=F y-F z:=by
   simp only [F,V,readKxPort_value φ d hd,sourceKxSub_read φ d hd,Pair.ev,plus,GammaActualKxLane.neg,GammaActualKxLane.value_add,GammaActualKxLane.value_neg]
   ring
 have hmul (y z:KP):F (sourceKxMul d u i q eu ei z y)=F y*F z:=by
   simp only [F,V,readKxPort_value φ d hd,sourceKxMul_read φ d hd]
   rw [actual_times_pair _ _ _ _ _ hu hi,mul_comm]
 have hm:(H.Monic):=(prodH_sized x U I0).1
 have hn:H.natDegree=x.dH:=(prodH_sized x U I0).2
 have hdegree:H.degree=x.dH:=by rw [degree_eq_natDegree hm.ne_zero,hn]
 have he:F∘D=H.coeff:=funext hD
 have hcut:pref (F∘S) (x.dH+28)=actualCut N (x.dH+28):=by
   ext k;rw [pref_coeff,actualCut_coeff];simp [hS,Function.comp_def]
 have hg:pref (fun k=>F (dv (sourceKxSub d) (fun y z=>sourceKxMul d u i q eu ei z y) D x.dH S 28 (x.dH+k))) 28=actualCut N (x.dH+28)/ₘ H:=by
   simp only [dv_map _ _ F hsub hmul,he,←hcut]
   exact dv_quotient_exact x.dH 28 H (F∘S) hm hdegree (monic_rejoin H x.dH hm hn)
 change pol φ d (sourceGeneralStartupG x.dH r (tagExp x) T d u i q eu ei a)=actualCut N (x.dH+28)/ₘ H
 rw [←hg]
 ext k
 rw [pol,polyOf_coeff,pref_coeff]
 by_cases hk:k<28 <;> simp [hk,F,V,sourceGeneralStartupG,sourceGeneralDV,sourceKxDV,D,S]
#print axioms sourceGeneralStartupG_quot
end AtlasD6SourceCell
