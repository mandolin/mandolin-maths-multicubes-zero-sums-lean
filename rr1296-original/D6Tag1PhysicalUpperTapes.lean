import D6Tag1UpperSameBank
import D6FLeft28
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial D6FormalActualPorts GammaActualFixedOneReplay
variable {I A K : Type*} [Fintype I] [CommRing A] [Field K] [CharZero K]
def pSub (d : I→A) (x y : Port I A) := pAdd d x (pNeg y)
theorem value_pSub (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0) (x y : Port I A) :
    value φ d (pSub d x y)=value φ d x-value φ d y := by
  simp [pSub,value_add φ d _ _ hd,value_neg,sub_eq_add_neg]

def pMonicStep (d : I→A) (D p : ℕ→Port I A) (b n i : ℕ) : Port I A :=
    if n ≤ i then pSub d (p i) (pMul (p (b+n)) (D (i-n))) else p i

def pMonicRem (d : I→A) (D : ℕ→Port I A) (b : ℕ) (p : ℕ→Port I A) : ℕ→ℕ→Port I A
  | 0 => p
  | n+1 => pMonicRem d D b (pMonicStep d D p b n) n

theorem physical_rem_tape (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (D p : ℕ→Port I A) (f u : K[X]) (b n : ℕ)
    (hD : ∀k,value φ d (D k)=f.coeff k) (hp : ∀k,value φ d (p k)=u.coeff k) (k : ℕ) :
    value φ d (pMonicRem d D b p n k)=(actualDVP f u b n).coeff k := by
  induction n generalizing p u k with
  | zero => exact hp k
  | succ n ih =>
    apply ih (pMonicStep d D p b n) (stepP f u b n) _ k
    intro i
    rw [stepP_coeff]
    by_cases h : n ≤ i
    · simp [pMonicStep,h,value_pSub φ d hd,value_mul,hD,hp]
    · simp [pMonicStep,h,hp]

theorem physical_rem_value (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (D p : ℕ→Port I A) (f u : K[X]) (b n : ℕ)
    (hD : ∀k,value φ d (D k)=f.coeff k) (hp : ∀k,value φ d (p k)=u.coeff k)
    (hm : f.Monic) (hf : f.natDegree=b) (hu : u.degree<((b+n:ℕ):WithBot ℕ)) (k : ℕ) :
    value φ d (pMonicRem d D b p n k)=(u%ₘf).coeff k := by
  rw [physical_rem_tape φ d hd D p f u b n hD hp,actualDVP_mod f u b n hm hf hu]

def pGammaG (d : I→A) (D y g0 tail : ℕ→Port I A) (ρ q : Port I A) (n k : ℕ) : Port I A :=
  let c := pMonicRem d D 9 (fun i=>pSub d (y i) (g0 i)) n k
  pAdd d (g0 k) (pAdd d (pMul c ρ) (pMul (tail k) q))

def pGammaV0 (d : I→A) (D p tail : ℕ→Port I A) (q : Port I A) (k : ℕ) : Port I A :=
  pAdd d (pSub d (p k) (pMonicRem d D 9 p 24 k)) (pMul (tail k) q)

theorem physical_gamma_g_tape (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (D y g0 tail : ℕ→Port I A) (ρ q : Port I A) (n k : ℕ)
    (D0 Y G0 T : K[X])
    (hD : ∀k,value φ d (D k)=D0.coeff k) (hY : ∀k,value φ d (y k)=Y.coeff k)
    (hG : ∀k,value φ d (g0 k)=G0.coeff k) (hT : ∀k,value φ d (tail k)=T.coeff k)
    (hm : D0.Monic) (hdd : D0.natDegree=9) (hP : (Y-G0).degree<((9+n:ℕ):WithBot ℕ)) :
    value φ d (pGammaG d D y g0 tail ρ q n k) =
      (G0+(C (value φ d ρ)*((Y-G0)%ₘ D0)+C (value φ d q)*T)).coeff k := by
  unfold pGammaG
  simp only [value_add φ d _ _ hd,value_mul,hG,hT,coeff_add,coeff_C_mul]
  have hr := physical_rem_value φ d hd D (fun i=>pSub d (y i) (g0 i)) D0 (Y-G0) 9 n hD
    (by intro j; rw [value_pSub φ d hd,hY,hG,coeff_sub]) hm hdd hP k
  rw [hr,mul_comm (value φ d ρ),mul_comm (value φ d q)]

theorem physical_gamma_alpha_tape (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (D p tail : ℕ→Port I A) (q : Port I A) (k : ℕ) (D0 P T : K[X])
    (hD : ∀k,value φ d (D k)=D0.coeff k) (hP : ∀k,value φ d (p k)=P.coeff k)
    (hT : ∀k,value φ d (tail k)=T.coeff k)
    (hm : D0.Monic) (hdd : D0.natDegree=9) (h33 : P.degree<(33:WithBot ℕ)) :
    value φ d (pGammaV0 d D p tail q k) =
        (P-P%ₘ D0+C (value φ d q)*T).coeff k := by
  have hr := physical_rem_value φ d hd D p D0 P 9 24 hD hP hm hdd h33 k
  simp only [pGammaV0,value_add φ d _ _ hd,value_pSub φ d hd,hP,hr,value_mul,hT,coeff_add,coeff_sub,coeff_C_mul]
  rw [mul_comm (value φ d q)]
#print axioms physical_rem_value
#print axioms physical_gamma_g_tape
#print axioms physical_gamma_alpha_tape


#print axioms physical_gamma_g_tape
#print axioms physical_gamma_alpha_tape
end D6Tag1ActualUpperPorts
