import D6Tag1SamePointFibreZero
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1PhysicalOrchestration
open D6Tag1ActualProjective D6PhysicalMovingInputs D6ActualMovingRest D6ActualMovingTwo D6Tag1ActualCRT
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def lowPad6 (p : Fin 5→PT) (i : Fin 6) := bankTape p i.val
def lowConstant6 (v : PT) : Fin 6→PT := fun i=>if i.val=0 then v else pConst 0
theorem lowPad6_poly (φ : A→+*K) (d : Fin 364→A) (v : Fin 5→PT) :
    pol φ d (lowPad6 v)=pol φ d v := by
  exact bankPoly_eq_of_coeffs φ d _ _ ((bank_poly_deg φ d v).trans_lt (by decide : 4<6))
    (fun i=>bankTape_coeff φ d v i.val)
theorem lowConstant6_poly (φ : A→+*K) (d : Fin 364→A) (v : PT) :
    pol φ d (lowConstant6 v)=C (value φ d v) := by
  apply bankPoly_eq_of_coeffs φ d
  · rw [natDegree_C]; decide
  · intro i
    by_cases h : i.val=0 <;> simp [lowConstant6,h,value_const,coeff_C]
noncomputable def realFibre2 (d raw : Fin 364→A) (q : A) (x y z E : PT) (u : Fin 6→PT) : RawFibre A 5 :=
  let p := projective d raw q 2 x y z E
  let t := x2Inv d raw q p.1
  let bD := coefficientD d raw q p.2.1 p.2.1 p.2.1 p.2.1 2
  ⟨dt2 p.2.1,u,lowPad6 (zTape t.1 p.2.1),initialRemainder d 6 bD (List.ofFn (vTape d q t.1 t.2 p.2.2))⟩
noncomputable def realFibre3 (d raw : Fin 364→A) (q : A) (x y z E : PT) (u : Fin 6→PT) : RawFibre A 5 :=
  let p := projective d raw q 3 x y z E
  let t := y3Inv d raw q p.2.1
  let h := f3Inv d raw q p.2.1
  let f := f3Value d raw q p.2.1
  ⟨dt3 d raw q p.2.1,u,lowPad6 (z3 p.1 t.1 h.1),lowConstant6 (v3 d q t.1 t.2 p.2.2 f h.1 h.2)⟩
theorem realFibre2_norm (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (x y z E : PT) (u : Fin 6→PT)
    (hInv : d (iRead 2)=raw (iRead 2)*(zInput 2 z).num+raw (iNext 2)*q)
    (hCenter : d (cRead 2)=raw (cRead 2)+raw (cNext 2)*q)
    (hl : value φ d x^3+16*value φ d z^3-value φ d y^2*value φ d z=φ q*value φ d E)
    (hi : d 169=raw 169*(projective d raw q 2 x y z E).1.num+raw 170*q) :
    let f := realFibre2 d raw q x y z E u
    (pol φ d f.D).Monic ∧ (pol φ d f.D).natDegree=6 ∧
      ((pol φ d f.z)^3-GammaActualLowerTerminal.P)%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.v := by
  let p := projective d raw q 2 x y z E
  let t := x2Inv d raw q p.1
  let P := pol φ d (dt2 p.2.1)
  let Q := movingDmath φ d raw q p.2.1 p.2.1 p.2.1 p.2.1 2
  let bD := coefficientD d raw q p.2.1 p.2.1 p.2.1 p.2.1 2
  let Z := zTape t.1 p.2.1
  let V := initialRemainder d 6 bD (List.ofFn (vTape d q t.1 t.2 p.2.2))
  have hD : P=Q := (physical_moving_D_tapes φ d raw q p.2.1 p.2.1 p.2.1 p.2.1).2.2.1
  have hm : P.Monic ∧ P.natDegree=6 := by
    rw [hD]
    exact moving_literal_monic_degree φ d raw q p.2.1 p.2.1 p.2.1 p.2.1 2
  have hz : (pol φ d Z)%ₘP=pol φ d Z := by
    apply (modByMonic_eq_self_iff hm.1).2
    rw [degree_eq_natDegree hm.1.ne_zero,hm.2]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (bank_poly_deg φ d Z).trans_lt (by decide : 4<6))
  have h := actual_two_from_lower φ d raw hd q x y z E hInv hCenter hl hi
  change (((pol φ d Z%ₘQ)^3-GammaActualLowerTerminal.P)%ₘQ)=C (φ q)*pol φ d V at h
  rw [←hD,hz] at h
  refine ⟨hm.1,hm.2,?_⟩
  change ((pol φ d (lowPad6 Z))^3-GammaActualLowerTerminal.P)%ₘP=C (φ q)*pol φ d V
  rw [lowPad6_poly]
  exact h
#print axioms realFibre2_norm
end D6Tag1ActualUpperPorts



