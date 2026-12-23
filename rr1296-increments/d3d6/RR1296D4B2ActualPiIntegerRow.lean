import RR1296D4B2ActualPiBasis
namespace RR1296D4B2ActualPiIntegerRow
open Module
variable {M : Type*} [AddCommGroup M]
/-- Integer row on the integral six-coordinate lattice, without extending it to a Q-linear row of the whole field. -/
theorem actual_phiold_integral_row (p : Fin 6→M) (φ : M→+ℤ) :
    φ (p 0)=φ (p 0) ∧ φ (-p 2-p 5)=-φ (p 2)-φ (p 5) ∧ φ (-p 4)=-φ (p 4) ∧
    φ (p 0+p 3)=φ (p 0)+φ (p 3) ∧ φ (p 2)=φ (p 2) ∧ φ (2•p 1+p 4)=2*φ (p 1)+φ (p 4) := by
  simp [map_sub,map_neg,map_add,map_nsmul,nsmul_eq_mul]
#print axioms actual_phiold_integral_row
end RR1296D4B2ActualPiIntegerRow
