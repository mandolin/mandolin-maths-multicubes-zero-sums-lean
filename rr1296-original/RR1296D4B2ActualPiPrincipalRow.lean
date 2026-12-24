import RR1296D4B2ActualPiOrderBasis
import RR1296D4B2ActualScalarEll
namespace RR1296D4B2ActualPiPrincipalRow
open AtlasIntegralBasis RR1296D4B2ActualPiOrderMul RR1296D4B2ActualPiOrderBasis RR1296D4B2PrimitiveBarRow RR1296D4B2ActualScalarEll Matrix Module
open scoped BigOperators
variable {O:Type*}[CommRing O]
noncomputable def integerPhi (B:Basis (Fin 6) ℤ O) (phi:Fin 6→ℤ) : O→+ℤ where
  toFun z:=∑ i,phi i*B.equivFun z i
  map_zero' := by simp
  map_add' x y:=by simp only [map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
lemma actual_pi_bar_product (p:O) (hp:p^6+2*p^3+2=0) (x:Fin 6→ℤ) :
    piEval p x*piEval p ((newMat x).adjugate *ᵥ AtlasSix.one6) = ((newMat x).det:O) := by
  rw [←piEval_newMul p hp,←newMat_action, mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,piEval_smul,piEval_one,mul_one]
lemma actual_pi_phi_row (B:Basis (Fin 6) ℤ O) (p:O) (hB:∀i,B i=p^i.val) (phi x:Fin 6→ℤ):
    integerPhi B phi (piEval p x)=AtlasSix.dot6 phi x := by
  change (∑ i,phi i*B.equivFun (piEval p x) i)=AtlasSix.dot6 phi x
  rw [actual_source_basis_repr B p hB];rfl
theorem actual_source_primitive_gamma (B:Basis (Fin 6) ℤ O) (p:O) (hB:∀i,B i=p^i.val) (hp:p^6+2*p^3+2=0) (x:Fin 6→ℤ) (r:ℕ) (hr:r.Prime)
    (hx:Algebra.norm ℤ (piEval p x)=(r:ℤ)) :
    ∃ phi:Fin 6→ℤ, AtlasSix.dot6 phi ((newMat x).adjugate*ᵥAtlasSix.one6)=1 := by
  let b:=((newMat x).adjugate*ᵥAtlasSix.one6)
  have H:piEval p x*piEval p b=(r:O) := by rw [actual_pi_bar_product p hp,actual_newMat_norm B p hB hp,hx,Int.cast_natCast]
  obtain ⟨phi,hphi⟩:=actual_primitive_bar_Bezout_row B r hr (piEval p x) (piEval p b) H hx
  exact ⟨phi,(actual_source_row B p hB phi b).trans hphi⟩
lemma source_rho_read (B:Basis (Fin 6) ℤ O) (p:O)(hB:∀i,B i=p^i.val)(hp:p^6+2*p^3+2=0)(phi x z:Fin 6→ℤ) :
    rho (piEval p ((newMat x).adjugate*ᵥAtlasSix.one6)) (integerPhi B phi) (piEval p z)=
    AtlasSix.dot6 phi (newMul ((newMat x).adjugate*ᵥAtlasSix.one6) z) := by
  unfold rho
  change integerPhi B phi (piEval p ((newMat x).adjugate*ᵥAtlasSix.one6)*piEval p z)=_
  rw [←piEval_newMul p hp,actual_pi_phi_row B p hB]
#print axioms actual_pi_bar_product
#print axioms actual_source_primitive_gamma
#print axioms source_rho_read
end RR1296D4B2ActualPiPrincipalRow

