import D6Tag1FixedDVSourceOrder
import D6Tag1LiteralKxMul
import D6Tag1StartupLiteralErrBank
set_option linter.all false
namespace D6Tag1FixedDV
open Polynomial GammaActualKxLane GammaActualKxUnified GammaActualFixedOneReplay
open D6FormalActualPorts D6Tag1ActualUpperPorts D6PhysicalActualELiteral D6ActualMovingTwo D6LiteralTapes
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
local notation "KP" => PhysicalKx (Fin 364) A
def fixedStartupLift (d : Fin 364→A) (u i q eu ei : PT) (H N : Nat→KP) : (Fin 28→PT)×(Fin 34→PT) :=
  let D := sourceDV (kxSub d) (kxMul d u i q eu ei) H 6 N 28
  (fun k=>kxVal d u i q (D (6+k.val)),literalStartupErr34 (fun k=>(D k.val).e))
set_option maxHeartbeats 580000 in
theorem fixedStartupLift_readback (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (u i q eu ei : PT) (H N : Nat→KP) (HP : K[X])
    (hHP : HP.Monic) (hdeg : HP.natDegree=6)
    (hH : ∀ k,value φ d (kxVal d u i q (H k))=HP.coeff k)
    (hU : value φ d u^3=2+value φ d q*value φ d eu)
    (hI : value φ d i^2= -1+value φ d q*value φ d ei)
    (HE NE : Nat→Expr K)
    (hbH : ∀ k<6,(H k).read φ d=(HE k).replay (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei))
    (hbN : ∀ k<34,(N k).read φ d=(NE k).replay (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei)) :
    let p := fixedStartupLift d u i q eu ei H N
    pol φ d p.1=pref (fun k=>value φ d (kxVal d u i q (N k))) 34 /ₘ HP ∧
    pol φ d p.2=∑ k∈Finset.range 6,C (((actualDV HE 6 NE 28 k).replay
      (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei)).e)*X^k := by
  let D := sourceDV (kxSub d) (kxMul d u i q eu ei) H 6 N 28
  let F := fun x=>value φ d (kxVal d u i q x)
  have hs (a b : KP) : F (kxSub d a b)=F a-F b := by
    simp only [F,kxVal_read φ d hd,kxSub_read φ d hd]
    simp only [Pair.ev,plus,neg,GammaActualKxLane.value_add,GammaActualKxLane.value_neg]
    ring
  have hm (a b : KP) : F (kxMul d u i q eu ei b a)=F a*F b := by
    simp only [F,kxVal_read φ d hd,kxMul_read φ d hd]
    rw [actual_times_pair _ _ _ _ _ hU hI,mul_comm]
  have hG := startupG28_read (kxSub d) (fun a b=>kxMul d u i q eu ei b a) F hs hm H N HP hHP hdeg hH
  refine ⟨?_,?_⟩
  · change pol φ d (fun k : Fin 28=>kxVal d u i q (D (6+k.val)))=_
    have hpref : pol φ d (fun k : Fin 28=>kxVal d u i q (D (6+k.val)))=
        pref (fun k=>F (D (6+k))) 28 := by
      ext k
      rw [pol,polyOf_coeff,pref_coeff]
      by_cases hk : k<28 <;> simp [hk,F]
    rw [hpref]
    exact hG
  · apply literalStartupErr34_read
    intro k
    exact congrArg Pair.e (sourceDV_err_low (kxSub d) (kxMul d u i q eu ei) (PhysicalKx.read φ d)
      _ _ _ _ _ (kxSub_read φ d hd) (kxMul_read φ d hd u i q eu ei)
      H N HE NE 6 28 hbH hbN k.val k.isLt)
#print axioms fixedStartupLift_readback
end D6Tag1FixedDV


