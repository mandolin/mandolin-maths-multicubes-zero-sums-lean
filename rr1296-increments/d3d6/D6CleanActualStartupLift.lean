import D6CleanActualStarterHN
namespace AtlasD6ActualStartupLift
open Polynomial D6PhysicalActualELiteral D6FormalActualPorts D6Tag1FixedDV GammaActualKxLane GammaActualFixedNorExpr GammaActualIntegralFixedHandoff GammaActualFixedOneReplay GammaActualFixedBasis GammaActualKxUnified
open AtlasD6ActualStarterHN
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
noncomputable def lift (d:Fin 364→A)(u i q eu ei:PT)(a:Fin 24→PT) :=
 fixedStartupLift d u i q eu ei (H d u i q eu ei) (N d u i q eu ei a)
theorem lift_read (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:PT)(a:Fin 24→PT)
 (hU:value φ d u^3=2+value φ d q*value φ d eu)(hI:value φ d i^2= -1+value φ d q*value φ d ei):
 let uu:=value φ d u
 let ii:=value φ d i
 let aa:=fun j=>value φ d (a j)
 let H0:=prodH D6PhysicalTag1.tag1 uu ii
 let N0:=normP D6Tag1G8.ab (fixedStart uu ii D6Tag1ActualBasis.sourceBasis aa)
 let HE:=hExpr D6PhysicalTag1.tag1
 let NE:=actualTake (nExpr D6Tag1G8.ab D6Tag1ActualBasis.sourceBasis aa) 34
 let p:=lift d u i q eu ei a
 pol φ d p.1=actualCut N0 34 /ₘ H0 ∧
 pol φ d p.2=∑ k∈Finset.range 6,C (((actualDV HE 6 NE 28 k).replay uu ii (value φ d q) (value φ d eu) (value φ d ei)).e)*X^k := by
 dsimp only
 have sz:=prodH_sized D6PhysicalTag1.tag1 (value φ d u) (value φ d i)
 have H0:=fixedStartupLift_readback φ d hd u i q eu ei (H d u i q eu ei) (N d u i q eu ei a)
   (prodH D6PhysicalTag1.tag1 (value φ d u) (value φ d i)) sz.1 sz.2
   (H_value φ d hd u i q eu ei hU hI) hU hI
   (hExpr D6PhysicalTag1.tag1) (actualTake (nExpr D6Tag1G8.ab D6Tag1ActualBasis.sourceBasis (fun j=>value φ d (a j))) 34)
   (fun k hk=>H_read φ d hd u i q eu ei k) (N_read φ d hd u i q eu ei a)
 have hp:pref (fun k=>value φ d (kxVal d u i q (N d u i q eu ei a k))) 34=
    actualCut (normP D6Tag1G8.ab (fixedStart (value φ d u) (value φ d i) D6Tag1ActualBasis.sourceBasis (fun j=>value φ d (a j)))) 34 := by
   ext k
   rw [pref_coeff]
   unfold actualCut
   by_cases hk:k<34
   · simp [hk,N_value φ d hd u i q eu ei a hU hI k hk]
     rw [Finset.sum_eq_single (⟨k,hk⟩:Fin 34)]
     · simp
     · intro x _ hx; have he:k≠x.val:=fun e=>hx (Fin.ext e.symm); simp [he]
     · simp
   · simp [hk]
     symm;apply Finset.sum_eq_zero;intro x _
     have he:k≠x.val:=fun e=>hk (e ▸ x.isLt)
     simp [he]
 exact ⟨H0.1.trans (congrArg (fun p=>p /ₘ _) hp),H0.2⟩
#print axioms lift_read
end AtlasD6ActualStartupLift