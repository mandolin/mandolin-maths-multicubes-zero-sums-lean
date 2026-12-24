import D6Tag1MaterializedFoldClear
import D6ActualMovingRest
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1PhysicalOrchestration
open D6Tag1ActualProjective D6PhysicalMovingInputs D6ActualMovingRest
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def lowConstant3 (t : PT) : Fin 3→PT := ![t,pConst 0,pConst 0]
theorem lowConstant3_poly (φ : A→+*K) (d : Fin 364→A) (t : PT) :
    pol φ d (lowConstant3 t)=C (value φ d t) := by
  simp [pol,polyOf,lowConstant3,value_const,Fin.sum_univ_succ]
noncomputable def realFibre0 (d raw : Fin 364→A) (q : A) (x y z E : PT) (u : Fin 3→PT) : RawFibre A 2 :=
  let p := projective d raw q 0 x y z E
  ⟨dt0 p.2.1,u,lowConstant3 (z0 p.1),lowConstant3 (v0 p.2.2)⟩
theorem realFibre0_norm (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (x y z E : PT) (u : Fin 3→PT)
    (hInv : d (iRead 0)=raw (iRead 0)*(zInput 0 z).num+raw (iNext 0)*q)
    (hCenter : d (cRead 0)=raw (cRead 0)+raw (cNext 0)*q)
    (hl : value φ d x^3+16*value φ d z^3-value φ d y^2*value φ d z=φ q*value φ d E) :
    let f := realFibre0 d raw q x y z E u
    (pol φ d f.D).Monic ∧ (pol φ d f.D).natDegree=3 ∧
      ((pol φ d f.z)^3-GammaActualLowerTerminal.P)%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.v := by
  let p := projective d raw q 0 x y z E
  let P := pol φ d (dt0 p.2.1)
  have hD : P=movingDmath φ d raw q p.2.1 p.2.1 p.2.1 p.2.1 0 :=
    (physical_moving_D_tapes φ d raw q p.2.1 p.2.1 p.2.1 p.2.1).1
  have hm : P.Monic ∧ P.natDegree=3 := by
    rw [hD]
    exact moving_literal_monic_degree φ d raw q p.2.1 p.2.1 p.2.1 p.2.1 0
  have hp (t : PT) : C (value φ d t)%ₘP=C (value φ d t) :=
    (modByMonic_eq_self_iff hm.1).2 ((degree_C_le).trans_lt (by rw [degree_eq_natDegree hm.1.ne_zero,hm.2]; decide))
  have h := actual_zero_from_lower φ d raw hd q x y z E hInv hCenter hl
  change (((C (value φ d (z0 p.1))%ₘmovingDmath φ d raw q p.2.1 p.2.1 p.2.1 p.2.1 0)^3-GammaActualLowerTerminal.P)%ₘmovingDmath φ d raw q p.2.1 p.2.1 p.2.1 p.2.1 0)=C (φ q)*(C (value φ d (v0 p.2.2))%ₘmovingDmath φ d raw q p.2.1 p.2.1 p.2.1 p.2.1 0) at h
  rw [←hD] at h
  rw [hp,hp] at h
  refine ⟨hm.1,hm.2,?_⟩
  change ((pol φ d (lowConstant3 (z0 p.1)))^3-GammaActualLowerTerminal.P)%ₘP=C (φ q)*pol φ d (lowConstant3 (v0 p.2.2))
  rw [lowConstant3_poly,lowConstant3_poly]
  exact h
#print axioms realFibre0_norm
end D6Tag1ActualUpperPorts



