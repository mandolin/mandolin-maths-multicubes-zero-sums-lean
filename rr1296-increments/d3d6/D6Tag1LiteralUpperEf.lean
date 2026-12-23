import D6PhysicalActualELiteral
import D6Tag1ActualMatrixBanks
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial D6FormalActualPorts D6Tag1ActualCRT D6PhysicalActualELiteral D6LiteralTapes
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def scaleRight {n : Nat} (a : Fin n→PT) (c : PT) (i : Fin n) : PT := pMul (a i) c
theorem pol_scaleRight (φ : A→+*K) (d : Fin 364→A) {n : Nat} (a : Fin n→PT) (c : PT) :
    pol φ d (scaleRight a c)=C (value φ d c)*pol φ d a := by
  have eq : scaleRight a c=sc c a := by
    funext i
    cases c
    cases a i
    simp [scaleRight,sc,pMul,mul_comm,add_comm]
  rw [eq,pol_sc]
def actualCubeHi (d : Fin 364→A) (Y W : Fin 9→PT) (q : PT) : Fin 25→PT :=
  mt d W (addT d
    (addT d (scaleRight (mt d Y Y) (pConst 3))
      (scaleRight (mt d Y W) (pMul (pConst 3) q)))
    (scaleRight (mt d W W) (pMul q q)))
theorem actualCubeHi_poly (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (Y W : Fin 9→PT) (q : PT) :
    pol φ d (actualCubeHi d Y W q)=
      GammaActualUpperCRT.cubeHigh (pol φ d Y) (pol φ d W) (C (value φ d q)) := by
  unfold actualCubeHi
  let a := scaleRight (mt d Y Y) (pConst 3)
  let b := scaleRight (mt d Y W) (pMul (pConst 3) q)
  let c := scaleRight (mt d W W) (pMul q q)
  change pol φ d (mt d W (addT d (addT d a b) c)) = _
  rw [pol_mul φ d hd W (addT d (addT d a b) c), pol_add φ d hd (addT d a b) c, pol_add φ d hd a b]
  dsimp only [a,b,c]
  rw [pol_scaleRight φ d (mt d Y Y) (pConst 3),
    pol_scaleRight φ d (mt d Y W) (pMul (pConst 3) q),
    pol_scaleRight φ d (mt d W W) (pMul q q),
    pol_mul φ d hd Y Y, pol_mul φ d hd Y W, pol_mul φ d hd W W]
  simp only [value_const,value_mul,map_ofNat,map_mul,C_ofNat,GammaActualUpperCRT.cubeHigh]
  ring
def actualEfBank (d : Fin 364→A) (D : Fin 10→PT) (Y W E : Fin 9→PT) (q : PT) (k : Fin 9) : PT :=
  pMonicRem d (bankTape D) 9 (bankTape (addT d E (actualCubeHi d Y W q))) 16 k.val
theorem actualEfBank_poly (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (Y W E : Fin 9→PT) (q : PT)
    (hm : (bankPoly φ d D).Monic) (hn : (bankPoly φ d D).natDegree=9) :
    bankPoly φ d (actualEfBank d D Y W E q)=
      (bankPoly φ d E+GammaActualUpperCRT.cubeHigh (bankPoly φ d Y) (bankPoly φ d W) (C (value φ d q)))%ₘbankPoly φ d D := by
  let a := addT d E (actualCubeHi d Y W q)
  let p := bankPoly φ d a
  have hp : p.degree < ((9+16:Nat):WithBot Nat) :=
    p.degree_le_natDegree.trans_lt (by
      have hl := bank_poly_deg φ d a
      exact_mod_cast (show p.natDegree < 25 by exact hl.trans_lt (by decide)))
  have ht : p=bankPoly φ d E+GammaActualUpperCRT.cubeHigh (bankPoly φ d Y) (bankPoly φ d W) (C (value φ d q)) := by
    change pol φ d a = _
    rw [pol_add φ d hd,actualCubeHi_poly φ d hd]
    rfl
  rw [←ht]
  apply bankPoly_eq_of_coeffs φ d
  · rw [←hn]
    exact natDegree_modByMonic_lt p hm (by intro h; rw [h,natDegree_one] at hn; omega)
  · intro k
    exact physical_rem_value φ d hd (bankTape D) (bankTape a) (bankPoly φ d D) p 9 16
      (bankTape_coeff φ d D) (bankTape_coeff φ d a) hm hn hp k.val
#print axioms actualCubeHi_poly
#print axioms actualEfBank_poly
end D6Tag1ActualUpperPorts



