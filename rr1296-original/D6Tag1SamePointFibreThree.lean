import D6Tag1SamePointFibreTwo
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1PhysicalOrchestration
open D6Tag1ActualProjective D6PhysicalMovingInputs D6ActualMovingRest D6ActualMovingTwo D6Tag1ActualCRT
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
theorem realFibre3_norm (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (x y z E : PT) (u : Fin 6→PT)
    (hInv : d (iRead 3)=raw (iRead 3)*(zInput 3 z).num+raw (iNext 3)*q)
    (hCenter : d (cRead 3)=raw (cRead 3)+raw (cNext 3)*q)
    (hl : value φ d x^3+4*value φ d z^3-value φ d y^2*value φ d z=φ q*value φ d E)
    (hi : d 171=raw 171*(pAdd d (projective d raw q 3 x y z E).2.1 (pConst 2)).num+raw 172*q)
    (hi' : d 173=raw 173*(f3Value d raw q (projective d raw q 3 x y z E).2.1).num+raw 174*q) :
    let f := realFibre3 d raw q x y z E u
    (pol φ d f.D).Monic ∧ (pol φ d f.D).natDegree=6 ∧
      ((pol φ d f.z)^3-GammaActualLowerTerminal.P)%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.v := by
  let p := projective d raw q 3 x y z E
  let t := y3Inv d raw q p.2.1
  let a := f3Inv d raw q p.2.1
  let f := f3Value d raw q p.2.1
  let P := pol φ d (dt3 d raw q p.2.1)
  let Q := movingDmath φ d raw q p.2.1 p.2.1 p.2.1 p.2.1 3
  let Z := z3 p.1 t.1 a.1
  let V := v3 d q t.1 t.2 p.2.2 f a.1 a.2
  have hD : P=Q := (physical_moving_D_tapes φ d raw q p.2.1 p.2.1 p.2.1 p.2.1).2.2.2
  have hm : P.Monic ∧ P.natDegree=6 := by
    rw [hD]
    exact moving_literal_monic_degree φ d raw q p.2.1 p.2.1 p.2.1 p.2.1 3
  have hz : (pol φ d Z)%ₘP=pol φ d Z := by
    apply (modByMonic_eq_self_iff hm.1).2
    rw [degree_eq_natDegree hm.1.ne_zero,hm.2]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (bank_poly_deg φ d Z).trans_lt (by decide : 4<6))
  have hv : C (value φ d V)%ₘP=C (value φ d V) :=
    (modByMonic_eq_self_iff hm.1).2 (degree_C_le.trans_lt (by rw [degree_eq_natDegree hm.1.ne_zero,hm.2]; decide))
  have h := actual_three_from_lower φ d raw hd q x y z E hInv hCenter hl hi hi'
  change (((pol φ d Z%ₘQ)^3-GammaActualLowerTerminal.P)%ₘQ)=C (φ q)*(C (value φ d V)%ₘQ) at h
  rw [←hD,hz,hv] at h
  refine ⟨hm.1,hm.2,?_⟩
  change ((pol φ d (lowPad6 Z))^3-GammaActualLowerTerminal.P)%ₘP=C (φ q)*pol φ d (lowConstant6 V)
  rw [lowPad6_poly,lowConstant6_poly]
  exact h
#print axioms realFibre3_norm
end D6Tag1ActualUpperPorts


