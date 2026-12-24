import D6ActualMovingTwo
set_option linter.all false
namespace D6ActualMovingRest
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalMovingInputs D6Tag1ActualProjective D6ActualMoving
variable {A K : Type*} [CommRing A] [Field K]
local notation "PT" => Port (Fin 364) A
def z0 (x : PT) := pMul (pConst 32) x
def v0 (E : PT) := pMul (pConst 8192) E
def z1 (x : PT) : Fin 3→PT := ![pConst 0,pConst 0,pMul (pConst (-8)) x]
def v1 (d : Fin 364→A) (q : A) (b t E : PT) : PT :=
  pMul (pConst (-8192))
    (pAdd d (pMul t (pAdd d (pConst 2) (pMul (pConst q) t))) (pMul (pMul b b) E))
def z3 (x b a : PT) : Fin 5→PT :=
  ![pConst 0,pConst 0,pConst 0,pConst 0,pMul (pMul (pMul (pConst (-2)) x) b) a]
def v3 (d : Fin 364→A) (q : A) (b t E f a h : PT) : PT :=
  pMul (pMul (pConst (-32768)) b)
    (pAdd d (pErr d (pConst 1) h (pConst q))
      (pMul (pMul (pMul
        (pAdd d (pMul t (pAdd d (pAdd d (pConst 2) (pMul (pConst q) t))
            (pNeg (pMul (pConst 4) b)))) (pMul (pMul E b) b)) f) f) (pPow a 3)))
theorem actual_low_tapes (φ : A→+*K) (d : Fin 364→A) (hd : ∀ i,φ (d i)≠0)
    (q : A) (x b t E f a h : PT) :
    value φ d (z0 x)=32*value φ d x ∧
    value φ d (v0 E)=8192*value φ d E ∧
    polyOf (value φ d ∘ z1 x)=C (-8*value φ d x)*X^2 ∧
    value φ d (v1 d q b t E)=
      -8192*(value φ d t*(2+φ q*value φ d t)+value φ d b^2*value φ d E) ∧
    polyOf (value φ d ∘ z3 x b a)=C (-2*value φ d x*value φ d b*value φ d a)*X^4 ∧
    value φ d (v3 d q b t E f a h)=
      -32768*value φ d b*(cbErr 1 (value φ d h) (φ q)+
        (value φ d t*(2+φ q*value φ d t-4*value φ d b)+value φ d E*value φ d b^2)*
          value φ d f^2*value φ d a^3) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    (simp [z0,v0,z1,v1,z3,v3,polyOf,Fin.sum_univ_succ,value_add φ d _ _ hd,
        value_mul,value_neg,value_const,value_pow,pErr_value φ d hd,map_ofNat,C_mul,C_ofNat])
  all_goals (try ring_nf) <;> tauto
#print axioms actual_low_tapes
end D6ActualMovingRest
namespace D6ActualMovingRest
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalMovingInputs D6Tag1ActualProjective D6ActualMoving
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
theorem actual_zero_remainder (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀ i,φ (d i)≠0)
    (q : A) (x y E : PT) (hp : 4*value φ d x^3+1-value φ d y^2=φ q*value φ d E) :
    let D:=movingDmath φ d raw q y y y y 0
    (((C (value φ d (z0 x))%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=
      C (φ q)*(C (value φ d (v0 E))%ₘD) := by
  let D:=movingDmath φ d raw q y y y y 0
  change (((C (value φ d (z0 x))%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=_
  obtain ⟨hz,hv,_⟩:=actual_low_tapes φ d hd q x x x E x x x
  rw [hz,hv]
  have hb:D=D0 (value φ d y) := by
    change (X^3+C (8*value φ d y))=_
    simp only [D0,C_mul,C_ofNat]
  rw [hb]
  exact production_zero _ _ _ _ hp (hb ▸ (moving_literal_monic_degree φ d raw q y y y y 0).1)
theorem actual_one_remainder (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀ i,φ (d i)≠0)
    (q : A) (x y E : PT) (hp : 4*value φ d x^3+1-value φ d y^2=φ q*value φ d E)
    (hi : d 167=raw 167*y.num+raw 168*q) :
    let bt:=y1Inv d raw q y
    let D:=movingDmath φ d raw q y y y y 1
    (((polyOf (value φ d ∘ z1 x)%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=
      C (φ q)*(C (value φ d (v1 d q bt.1 bt.2 E))%ₘD) := by
  let bt:=y1Inv d raw q y
  let D:=movingDmath φ d raw q y y y y 1
  change (((polyOf (value φ d ∘ z1 x)%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=
      C (φ q)*(C (value φ d (v1 d q bt.1 bt.2 E))%ₘD)
  obtain ⟨_,_,hz,hv,_⟩:=actual_low_tapes φ d hd q x bt.1 bt.2 E x x x
  rw [hz,hv]
  have hb:D=D1 (value φ d bt.1) := by
    change (X^3+C (8*value φ d bt.1))=_
    simp only [D1,C_mul,C_ofNat]
  rw [hb]
  exact production_one _ _ _ _ _ _ hp (physical_session_inverse φ d hd 167 _ q _ _ hi)
      (hb ▸ (moving_literal_monic_degree φ d raw q y y y y 1).1)
theorem actual_three_remainder (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀ i,φ (d i)≠0)
    (q : A) (x y E : PT) (hp : value φ d x^3+4-value φ d y^2=φ q*value φ d E)
    (hi : d 171=raw 171*(pAdd d y (pConst 2)).num+raw 172*q)
    (hi' : d 173=raw 173*(f3Value d raw q y).num+raw 174*q) :
    let bt:=y3Inv d raw q y
    let ah:=f3Inv d raw q y
    let f:=f3Value d raw q y
    let D:=movingDmath φ d raw q y y y y 3
    (((polyOf (value φ d ∘ z3 x bt.1 ah.1)%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=
      C (φ q)*(C (value φ d (v3 d q bt.1 bt.2 E f ah.1 ah.2))%ₘD) := by
  let bt:=y3Inv d raw q y
  let ah:=f3Inv d raw q y
  let f:=f3Value d raw q y
  let D:=movingDmath φ d raw q y y y y 3
  change (((polyOf (value φ d ∘ z3 x bt.1 ah.1)%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=
      C (φ q)*(C (value φ d (v3 d q bt.1 bt.2 E f ah.1 ah.2))%ₘD)
  obtain ⟨_,_,_,_,hz,hv⟩:=actual_low_tapes φ d hd q x bt.1 bt.2 E f ah.1 ah.2
  rw [hz,hv]
  have hb:D=D3 (value φ d f) := by
    change (X^6-C (64*value φ d f))=_
    simp only [D3,C_mul,C_ofNat]
  have hB := physical_session_inverse φ d hd 171 _ q _ _ hi
  change value φ d bt.1*value φ d (pAdd d y (pConst 2))=1+φ q*value φ d bt.2 at hB
  rw [value_add φ d _ _ hd,value_const,map_ofNat] at hB
  have hF : value φ d f=1-4*value φ d bt.1 := by
    simp [f,bt,f3Value,value_add φ d _ _ hd,value_const,value_neg,value_mul,map_ofNat,sub_eq_add_neg]
  rw [hb]
  exact production_three _ _ _ _ _ _ _ _ _ hp hF hB
      (physical_session_inverse φ d hd 173 _ q _ _ hi')
      (hb ▸ (moving_literal_monic_degree φ d raw q y y y y 3).1)
#print axioms actual_zero_remainder
#print axioms actual_one_remainder
#print axioms actual_three_remainder
end D6ActualMovingRest



namespace D6ActualMovingRest
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalMovingInputs D6Tag1ActualProjective
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
theorem actual_zero_from_lower (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀ i,φ (d i)≠0)
    (q : A) (x y z E : PT)
    (hInv : d (iRead 0)=raw (iRead 0)*(zInput 0 z).num+raw (iNext 0)*q)
    (hCenter : d (cRead 0)=raw (cRead 0)+raw (cNext 0)*q)
    (hlower : value φ d x^3+16*value φ d z^3-value φ d y^2*value φ d z=φ q*value φ d E) :
    let p:=projective d raw q 0 x y z E
    let D:=movingDmath φ d raw q p.2.1 p.2.1 p.2.1 p.2.1 0
    (((C (value φ d (z0 p.1))%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=
      C (φ q)*(C (value φ d (v0 p.2.2))%ₘD) := by
  have H := actual_four_projective φ d raw hd q 0 x y z E hInv hCenter (by exact hlower)
  apply actual_zero_remainder φ d raw hd q _ _ _ 
  norm_num [band,phase] at H ⊢
  exact H
#print axioms actual_zero_from_lower
theorem actual_one_from_lower (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀ i,φ (d i)≠0)
    (q : A) (x y z E : PT)
    (hInv : d (iRead 1)=raw (iRead 1)*(zInput 1 z).num+raw (iNext 1)*q)
    (hCenter : d (cRead 1)=raw (cRead 1)+raw (cNext 1)*q)
    (hlower : value φ d x^3+16*value φ d z^3-value φ d y^2*value φ d z=φ q*value φ d E)
    (hi : d 167=raw 167*(projective d raw q 1 x y z E).2.1.num+raw 168*q) :
    let p:=projective d raw q 1 x y z E
    let bt:=y1Inv d raw q p.2.1
    let D:=movingDmath φ d raw q p.2.1 p.2.1 p.2.1 p.2.1 1
    (((polyOf (value φ d ∘ z1 p.1)%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=
      C (φ q)*(C (value φ d (v1 d q bt.1 bt.2 p.2.2))%ₘD) := by
  have H := actual_four_projective φ d raw hd q 1 x y z E hInv hCenter (by exact hlower)
  apply actual_one_remainder φ d raw hd q _ _ _ _ hi
  norm_num [band,phase] at H ⊢
  exact H
#print axioms actual_one_from_lower
theorem actual_three_from_lower (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀ i,φ (d i)≠0)
    (q : A) (x y z E : PT)
    (hInv : d (iRead 3)=raw (iRead 3)*(zInput 3 z).num+raw (iNext 3)*q)
    (hCenter : d (cRead 3)=raw (cRead 3)+raw (cNext 3)*q)
    (hlower : value φ d x^3+4*value φ d z^3-value φ d y^2*value φ d z=φ q*value φ d E)
    (hi : d 171=raw 171*(pAdd d (projective d raw q 3 x y z E).2.1 (pConst 2)).num+raw 172*q)
    (hi' : d 173=raw 173*(f3Value d raw q (projective d raw q 3 x y z E).2.1).num+raw 174*q) :
    let p:=projective d raw q 3 x y z E
    let bt:=y3Inv d raw q p.2.1
    let ah:=f3Inv d raw q p.2.1
    let f:=f3Value d raw q p.2.1
    let D:=movingDmath φ d raw q p.2.1 p.2.1 p.2.1 p.2.1 3
    (((polyOf (value φ d ∘ z3 p.1 bt.1 ah.1)%ₘD)^3-GammaActualLowerTerminal.P)%ₘD)=
      C (φ q)*(C (value φ d (v3 d q bt.1 bt.2 p.2.2 f ah.1 ah.2))%ₘD) := by
  have H := actual_four_projective φ d raw hd q 3 x y z E hInv hCenter (by exact hlower)
  apply actual_three_remainder φ d raw hd q _ _ _ _ hi hi'
  norm_num [band,phase] at H ⊢
  exact H
#print axioms actual_three_from_lower
end D6ActualMovingRest




