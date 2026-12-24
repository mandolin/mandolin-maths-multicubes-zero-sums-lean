import D6PhysicalMovingInputs
import D6PhysicalTag1Projective
set_option linter.all false
namespace D6ActualMovingTwo
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalMovingInputs D6Tag1ActualProjective
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def poleP : Fin 7 → PT := ![pConst (-8192),pConst 0,pConst 0,pConst 0,pConst 0,pConst 0,pConst 128]
def poleF : Fin 7 → PT := ![pConst (-2048),pConst 0,pConst 0,pConst 0,pConst 0,pConst 0,pConst 32]
def zTape (b y : PT) : Fin 5 → PT :=
  ![pConst 0,pMul (pMul (pConst 8) b) y,pConst 0,pConst 0,b]
def vTape (d : Fin 364 → A) (q : A) (b t E : PT) (i : Fin 7) : PT :=
  pAdd d (pMul (poleP i) (pErr d (pConst 1) t (pConst q)))
    (pNeg (pMul (poleF i) (pMul (pPow b 3) E)))
theorem actual_two_tapes (φ : A→+*K) (d : Fin 364→A) (hd : ∀ i,φ (d i) ≠ 0) (q : A) (b t y E : PT) :
    polyOf (value φ d ∘ zTape b y)=C (value φ d b)*X*(C (8*value φ d y)+X^3) ∧
    polyOf (value φ d ∘ vTape d q b t E)=
       GammaActualLowerTerminal.P*C (D6ActualMoving.cbErr 1 (value φ d t) (φ q))-
        (32*X^6-2048)*C (value φ d b^3*value φ d E) := by
  constructor
  · simp [polyOf,zTape,Fin.sum_univ_succ,value_const,map_ofNat,C_ofNat,value_mul]
    ring
  · simp [polyOf,vTape,poleP,poleF,Fin.sum_univ_succ,value_add φ d _ _ hd,value_const,map_ofNat,C_ofNat,value_mul,
      value_neg,value_pow,pErr_value φ d hd,GammaActualLowerTerminal.P,C_add,C_neg,C_mul]
    ring
#print axioms actual_two_tapes
end D6ActualMovingTwo


namespace D6ActualMovingTwo
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalMovingInputs D6Tag1ActualProjective
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
theorem pref_tape (φ : A→+*K) (d : Fin 364→A) {l : Nat} (a : Fin l→PT)
    (n : Nat) (hl : l≤n) :
    pref (value φ d ∘ padded (List.ofFn a)) n=polyOf (value φ d ∘ a) := by
  ext k
  rw [pref_coeff]
  by_cases hk:k<n
  · simpa only [if_pos hk, Function.comp_apply] using value_padded_polyOf φ d a k
  · rw [if_neg hk,polyOf_coeff,dif_neg (by omega)]
theorem dv_tape (φ : A→+*K) (d : Fin 364→A) (hd : ∀ i,φ (d i)≠0)
    {l n : Nat} (a : Fin l→PT) (b : Nat→PT) (D : K[X]) (hm : D.Monic)
    (hn : D.natDegree=n) (hb : ∀k,value φ d (b k)=D.coeff k) :
    polyOf (value φ d ∘ initialRemainder d n b (List.ofFn a))=
      polyOf (value φ d ∘ a)%ₘD := by
  have hdeg : D.degree=n := by rw [degree_eq_natDegree hm.ne_zero,hn]
  ext k
  rw [polyOf_coeff]
  by_cases h:k<n
  · rw [dif_pos h]
    exact initial_physical_dv φ d hd n _ D _ b hm hdeg (monic_rejoin D n hm hn) hb
      (pref_tape φ d a _ (by simp; omega)) ⟨k,h⟩
  · rw [dif_neg h]
    symm
    apply coeff_eq_zero_of_degree_lt
    exact (degree_modByMonic_lt _ hm).trans_le (by rw [hdeg]; exact_mod_cast Nat.le_of_not_gt h)
#print axioms dv_tape
end D6ActualMovingTwo


namespace D6ActualMovingTwo
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalMovingInputs D6Tag1ActualProjective D6ActualMoving
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
theorem actual_two_remainder (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀ i,φ (d i) ≠ 0)
    (q : A) (x y E : PT)
    (hp : 4*value φ d x^3+1-value φ d y^2=φ q*value φ d E)
    (hi : d 169=raw 169*x.num+raw 170*q) :
    let bt := x2Inv d raw q x
    let D := movingDmath φ d raw q y y y y 2
    let bD := coefficientD d raw q y y y y 2
    let z := polyOf (value φ d ∘ zTape bt.1 y)
    let v := polyOf (value φ d ∘ initialRemainder d 6 bD (List.ofFn (vTape d q bt.1 bt.2 E)))
    (((z%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=C (φ q)*v := by
  let bt:=x2Inv d raw q x
  let D:=movingDmath φ d raw q y y y y 2
  let bD:=coefficientD d raw q y y y y 2
  change (((polyOf (value φ d ∘ zTape bt.1 y)%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=
    C (φ q)*polyOf (value φ d ∘ initialRemainder d 6 bD (List.ofFn (vTape d q bt.1 bt.2 E)))
  have hi' : value φ d bt.1*value φ d x=1+φ q*value φ d bt.2 :=
    physical_session_inverse φ d hd 169 _ q _ _ hi
  have HM := moving_literal_monic_degree φ d raw q y y y y 2
  change D.Monic ∧ D.natDegree=6 at HM
  rw [dv_tape φ d hd _ bD D HM.1 HM.2 (actual_four_D_source φ d raw q y y y y 2)]
  obtain ⟨hz,hv⟩:=actual_two_tapes φ d hd q bt.1 bt.2 y E
  rw [hz,hv]
  have hb : D=D2 (value φ d y) := by
    change (X^6+C (16*value φ d y)*X^3+64)=_
    simp only [D2,C_mul,C_ofNat]
  rw [hb]
  exact production_two _ _ _ _ _ _ hp hi' (hb ▸ HM.1)
#print axioms actual_two_remainder
end D6ActualMovingTwo


namespace D6ActualMovingTwo
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalMovingInputs D6Tag1ActualProjective
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
theorem actual_two_from_lower (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀ i,φ (d i) ≠ 0)
    (q : A) (x y z E : PT)
    (hInv : d (iRead 2)=raw (iRead 2)*(zInput 2 z).num+raw (iNext 2)*q)
    (hCenter : d (cRead 2)=raw (cRead 2)+raw (cNext 2)*q)
    (hlower : value φ d x^3+16*value φ d z^3-value φ d y^2*value φ d z=φ q*value φ d E)
    (hi : d 169=raw 169*(projective d raw q 2 x y z E).1.num+raw 170*q) :
    let p := projective d raw q 2 x y z E
    let bt := x2Inv d raw q p.1
    let y := p.2.1
    let D := movingDmath φ d raw q y y y y 2
    let bD := coefficientD d raw q y y y y 2
    let s := polyOf (value φ d ∘ zTape bt.1 y)
    let v := polyOf (value φ d ∘ initialRemainder d 6 bD (List.ofFn (vTape d q bt.1 bt.2 p.2.2)))
    (((s%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=C (φ q)*v := by
  have H := actual_four_projective φ d raw hd q 2 x y z E hInv hCenter (by exact hlower)
  apply actual_two_remainder φ d raw hd q _ _ _ _ hi
  norm_num [band,phase] at H ⊢
  exact H
#print axioms actual_two_from_lower
end D6ActualMovingTwo



