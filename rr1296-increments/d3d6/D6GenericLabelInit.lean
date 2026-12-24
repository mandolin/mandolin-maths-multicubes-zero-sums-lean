import D6GenericLabelDV
import D6GenericLabelABC
set_option linter.all false
namespace AtlasD6GenericLabelInit
open Polynomial Matrix GammaActualKxLane GammaActualKxUnified GammaActualFixedOneReplay GammaActualFixedBasis
open GammaActualIntegralFixedHandoff GammaActualAllFixedNat GammaActualActiveFloor
open D6FormalActualPorts D6Tag1ActualUpperPorts D6PhysicalActualELiteral D6ActualMovingTwo D6LiteralTapes D6Tag1FixedDV
open AtlasD6GenericLabelDV D6PhysicalQuotient D6PhysicalMovingInputs D6Tag1PhysicalOrchestration
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
local notation "KP" => PhysicalKx (Fin 364) A
set_option maxHeartbeats 650000 in
theorem label_initial_residual {r j:Type*}[Fintype r][Fintype j]
    (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)
    (u i q eu ei:PT)(x:Tag)(tail:Nat)(H N:Nat→KP)
    (ab:r→Nat×Nat)(B:Matrix r j (Six K))(a:j→K)(U I W:K)
    (hU:value φ d u^3=2+value φ d q*value φ d eu)
    (hI:value φ d i^2= -1+value φ d q*value φ d ei)
    (hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
    (hOld:∀ s t:K, (s=U ∨ s=U*W ∨ s=U*W^2) → (t=I ∨ t= -I) →
       OldRows s t x ab (fixedStart s t B a))
    (hH:∀k,value φ d (kxVal d u i q (H k))=(prodH x (value φ d u) (value φ d i)).coeff k)
    (hN:∀k,value φ d (kxVal d u i q (N k))=(normP ab (fixedStart (value φ d u) (value φ d i) B a)).coeff k)
    (hReadH:∀k<x.dH,(H k).read φ d=(hExpr x k).replay (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei))
    (hReadN:∀k,(N k).read φ d=(nExpr ab B a k).replay (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei))
    (hdegN:(normP ab (fixedStart (value φ d u) (value φ d i) B a)).natDegree<x.dH+28+tail) :
    let HP:=prodH x (value φ d u) (value φ d i)
    let NP:=normP ab (fixedStart (value φ d u) (value φ d i) B a)
    let out:=labelStartupLift d u i q eu ei x.dH tail H N
    NP=HP*pol φ d out.1+C (value φ d q)*pol φ d out.2 := by
  let HP:=prodH x (value φ d u) (value φ d i)
  let NP:=normP ab (fixedStart (value φ d u) (value φ d i) B a)
  let out:=labelStartupLift d u i q eu ei x.dH tail H N
  have hhs:=prodH_sized x (value φ d u) (value φ d i)
  have hread:=labelStartupLift_readback φ d hd u i q eu ei x.dH tail H N HP hhs.1 hhs.2 hH hU hI
     (hExpr x) (actualTake (nExpr ab B a) (x.dH+28)) hReadH
     (fun k hk=>by rw [hReadN k];simp [actualTake,hk])
  have hpref:pref (fun k=>value φ d (kxVal d u i q (N k))) (x.dH+28)=actualCut NP (x.dH+28):=by
    ext k
    rw [pref_coeff,actualCut_coeff]
    by_cases hk:k<x.dH+28 <;> simp [hk,hN,NP]
  have hG:pol φ d out.1=(actualCut NP (x.dH+28))/ₘ HP:=by rw [hread.1,hpref]
  change NP=HP*pol φ d out.1+C (value φ d q)*pol φ d out.2
  rw [hG]
  conv_rhs=>rw [add_comm]
  apply sub_eq_iff_eq_add.mp
  ext k
  rw [coeff_C_mul]
  by_cases hk:k<x.dH+28+tail
  · have hs:=actual_fixed_merged_error x ab B a k (value φ d q) (value φ d u) (value φ d i) (value φ d eu) (value φ d ei) U I W hU hI hu hi hw hw' hOld
    dsimp only at hs
    rw [pol,polyOf_coeff]
    rw [dif_pos hk]
    change (NP-HP*(actualCut NP (x.dH+28)/ₘ HP)).coeff k=_
    rw [show (NP-HP*(actualCut NP (x.dH+28)/ₘ HP)).coeff k = _ from hs]; rw [show ((value φ d) ∘ out.2) ⟨k,hk⟩ = _ from hread.2 ⟨k,hk⟩]
    by_cases hlo:k<x.dH
    · simp [hlo]
    · by_cases hhi:x.dH+28≤k
      · simp only [hlo,hhi,if_false,if_true]
        exact congrArg (fun z=>value φ d q*z) (congrArg Pair.e (hReadN k)).symm
      · simp [hlo,hhi]
  · rw [pol,polyOf_coeff]
    rw [dif_neg hk,mul_zero,coeff_sub]
    have hz:(NP.coeff k)=0:=coeff_eq_zero_of_natDegree_lt (hdegN.trans_le (Nat.le_of_not_gt hk))
    rw [hz,zero_sub,neg_eq_zero]
    have hcut:=actualCut_deg NP (x.dH+28)
    have hsum: ((actualCut NP (x.dH+28))%ₘ HP+HP*(actualCut NP (x.dH+28)/ₘ HP))=actualCut NP (x.dH+28):=modByMonic_add_div _ _
    have hrem: ((actualCut NP (x.dH+28))%ₘ HP).coeff k=0:=by
      have hg:=degree_modByMonic_lt (actualCut NP (x.dH+28)) hhs.1
      rw [degree_eq_natDegree hhs.1.ne_zero,hhs.2] at hg
      exact coeff_eq_zero_of_degree_lt (hg.trans_le (by exact_mod_cast (show x.dH≤k by omega)))
    have hc:=congrArg (fun p:K[X]=>p.coeff k) hsum
    change ((actualCut NP (x.dH+28))%ₘ HP+HP*(actualCut NP (x.dH+28)/ₘ HP)).coeff k = (actualCut NP (x.dH+28)).coeff k at hc
    rw [coeff_add,hrem,zero_add,actualCut_coeff,if_neg (show ¬k<x.dH+28 by omega)] at hc
    exact hc
#print axioms label_initial_residual
end AtlasD6GenericLabelInit