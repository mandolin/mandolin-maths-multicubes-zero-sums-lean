import D6Tag1FixedStartupFullReadback
set_option linter.all false
namespace AtlasD6GenericLabelDV
open D6PhysicalQuotient D6PhysicalMovingInputs Polynomial GammaActualKxLane GammaActualKxUnified GammaActualFixedOneReplay
open D6FormalActualPorts D6Tag1ActualUpperPorts D6PhysicalActualELiteral D6ActualMovingTwo D6LiteralTapes D6Tag1FixedDV
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
local notation "KP" => PhysicalKx (Fin 364) A
variable {B:Type*}
theorem label_startupG28_read (sub mul : B→B→B) (read : B→K)
    (hs : ∀ a b,read (sub a b)=read a-read b)
    (hm : ∀ a b,read (mul a b)=read a*read b)
    (D s : Nat→B) (h:Nat) (H : K[X]) (hH : H.Monic) (hn : H.natDegree=h)
    (hD : ∀ k,read (D k)=H.coeff k) :
    pref (fun k=>read (dv sub mul D h s 28 (h+k))) 28=
      (pref (read∘s) (h+28))/ₘH := by
  have hdegree : H.degree=h := by rw [degree_eq_natDegree hH.ne_zero,hn]
  have he : read∘D=H.coeff := funext hD
  simp only [dv_map sub mul read hs hm,he]
  exact dv_quotient_exact h 28 H (read∘s) hH hdegree (monic_rejoin H h hH hn)
def labelStartupLift (d : Fin 364→A) (u i q eu ei : PT) (h tail:Nat) (H N : Nat→KP) :
    (Fin 28→PT)×(Fin (h+28+tail)→PT) :=
  let D := sourceDV (kxSub d) (kxMul d u i q eu ei) H h N 28
  (fun k=>kxVal d u i q (D (h+k.val)),fun k=>if k.val<h then (D k.val).e else if h+28≤k.val then (N k.val).e else pConst 0)
set_option maxHeartbeats 580000 in
theorem labelStartupLift_readback (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (u i q eu ei : PT) (h tail:Nat) (H N : Nat→KP) (HP : K[X])
    (hHP : HP.Monic) (hdeg : HP.natDegree=h)
    (hH : ∀ k,value φ d (kxVal d u i q (H k))=HP.coeff k)
    (hU : value φ d u^3=2+value φ d q*value φ d eu)
    (hI : value φ d i^2= -1+value φ d q*value φ d ei)
    (HE NE : Nat→Expr K)
    (hbH : ∀ k<h,(H k).read φ d=(HE k).replay (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei))
    (hbN : ∀ k<h+28,(N k).read φ d=(NE k).replay (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei)) :
    let p := labelStartupLift d u i q eu ei h tail H N
    pol φ d p.1=pref (fun k=>value φ d (kxVal d u i q (N k))) (h+28) /ₘ HP ∧
    (∀ k:Fin (h+28+tail), value φ d (p.2 k) =
      if k.val<h then ((actualDV HE h NE 28 k.val).replay
       (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei)).e
      else if h+28≤k.val then value φ d (N k.val).e else 0) := by
  let D := sourceDV (kxSub d) (kxMul d u i q eu ei) H h N 28
  let F := fun x=>value φ d (kxVal d u i q x)
  have hs (a b : KP) : F (kxSub d a b)=F a-F b := by
    simp only [F,kxVal_read φ d hd,kxSub_read φ d hd]
    simp only [Pair.ev,plus,neg,GammaActualKxLane.value_add,GammaActualKxLane.value_neg]
    ring
  have hm (a b : KP) : F (kxMul d u i q eu ei b a)=F a*F b := by
    simp only [F,kxVal_read φ d hd,kxMul_read φ d hd]
    rw [actual_times_pair _ _ _ _ _ hU hI,mul_comm]
  have hG := label_startupG28_read (kxSub d) (fun a b=>kxMul d u i q eu ei b a) F hs hm H N h HP hHP hdeg hH
  refine ⟨?_,?_⟩
  · change pol φ d (fun k : Fin 28=>kxVal d u i q (D (h+k.val)))=_
    have hpref : pol φ d (fun k : Fin 28=>kxVal d u i q (D (h+k.val)))=
        pref (fun k=>F (D (h+k))) 28 := by
      ext k
      rw [pol,polyOf_coeff,pref_coeff]
      by_cases hk : k<28 <;> simp [hk,F]
    rw [hpref]
    exact hG
  · intro k
    change value φ d (if k.val<h then (D k.val).e else if h+28≤k.val then (N k.val).e else pConst 0)=_
    by_cases hk:k.val<h
    · simp only [hk,if_true]
      exact congrArg Pair.e (sourceDV_err_low (kxSub d) (kxMul d u i q eu ei) (PhysicalKx.read φ d)
        _ _ _ _ _ (kxSub_read φ d hd) (kxMul_read φ d hd u i q eu ei)
        H N HE NE h 28 hbH hbN k.val hk)
    · simp only [hk,if_false]
      by_cases hhi:h+28≤k.val <;> simp [hhi,value_const]
#print axioms labelStartupLift_readback
end AtlasD6GenericLabelDV