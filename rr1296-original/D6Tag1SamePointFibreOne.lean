import D6Tag1SamePointFibreZero
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1PhysicalOrchestration
open D6Tag1ActualProjective D6PhysicalMovingInputs D6ActualMovingRest
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def realFibre1 (d raw : Fin 364→A) (q : A) (x y z E : PT) (u : Fin 3→PT) : RawFibre A 2 :=
  let p := projective d raw q 1 x y z E
  let t := y1Inv d raw q p.2.1
  ⟨dt1 d raw q p.2.1,u,z1 p.1,lowConstant3 (v1 d q t.1 t.2 p.2.2)⟩
theorem realFibre1_norm (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (x y z E : PT) (u : Fin 3→PT)
    (hInv : d (iRead 1)=raw (iRead 1)*(zInput 1 z).num+raw (iNext 1)*q)
    (hCenter : d (cRead 1)=raw (cRead 1)+raw (cNext 1)*q)
    (hl : value φ d x^3+16*value φ d z^3-value φ d y^2*value φ d z=φ q*value φ d E)
    (hi : d 167=raw 167*(projective d raw q 1 x y z E).2.1.num+raw 168*q) :
    let f := realFibre1 d raw q x y z E u
    (pol φ d f.D).Monic ∧ (pol φ d f.D).natDegree=3 ∧
      ((pol φ d f.z)^3-GammaActualLowerTerminal.P)%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.v := by
  let p := projective d raw q 1 x y z E
  let t := y1Inv d raw q p.2.1
  let P := pol φ d (dt1 d raw q p.2.1)
  let Q := movingDmath φ d raw q p.2.1 p.2.1 p.2.1 p.2.1 1
  have hD : P=Q := (physical_moving_D_tapes φ d raw q p.2.1 p.2.1 p.2.1 p.2.1).2.1
  have hm : P.Monic ∧ P.natDegree=3 := by
    rw [hD]
    exact moving_literal_monic_degree φ d raw q p.2.1 p.2.1 p.2.1 p.2.1 1
  have hp (v : PT) : C (value φ d v)%ₘP=C (value φ d v) :=
    (modByMonic_eq_self_iff hm.1).2 (degree_C_le.trans_lt (by rw [degree_eq_natDegree hm.1.ne_zero,hm.2]; decide))
  have hz : (pol φ d (z1 p.1))%ₘP=pol φ d (z1 p.1) := by
    apply (modByMonic_eq_self_iff hm.1).2
    rw [degree_eq_natDegree hm.1.ne_zero,hm.2]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (D6Tag1ActualCRT.bank_poly_deg φ d (z1 p.1)).trans_lt (by decide : 2<3))
  have h := actual_one_from_lower φ d raw hd q x y z E hInv hCenter hl hi
  change (((pol φ d (z1 p.1)%ₘQ)^3-GammaActualLowerTerminal.P)%ₘQ)=C (φ q)*(C (value φ d (v1 d q t.1 t.2 p.2.2))%ₘQ) at h
  rw [←hD,hz,hp] at h
  refine ⟨hm.1,hm.2,?_⟩
  change ((pol φ d (z1 p.1))^3-GammaActualLowerTerminal.P)%ₘP=C (φ q)*pol φ d (lowConstant3 (v1 d q t.1 t.2 p.2.2))
  rw [lowConstant3_poly]
  exact h
#print axioms realFibre1_norm
end D6Tag1ActualUpperPorts

