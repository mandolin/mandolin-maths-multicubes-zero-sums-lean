import RR1296D4B2ActualCenteredResidueTrace
import RR1296D4B2ActualNuCenterTrace
namespace RR1296D4B2ActualResidueChiBinding
open RR1296D4B2ActualCenteredResidueMat RR1296D4B2ActualCenteredOrderBasis RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualCenteredTrace RR1296D4B2ActualNuRow RR1296D4B2ActualCenteredResidueTrace AtlasMaskTensor Module Matrix
open scoped BigOperators
variable {K S O:Type*}[Field K][CommRing S][Algebra K S][CommRing O]
noncomputable def residueChi (Bq:Basis (Fin 16×Fin 6) K S) : S→ₗ[K]K where
  toFun x := Matrix.trace (LinearMap.toMatrix Bq Bq (Algebra.lmul K S x))/6
  map_add' x y := by simp [map_add,Matrix.trace_add,add_div]
  map_smul' a x := by simp [map_smul,Matrix.trace_smul,smul_eq_mul,mul_div_assoc]
lemma actual_chi_cast (f:O→+*S)(B:Basis (Fin 16×Fin 6) ℤ O)(Bq:Basis (Fin 16×Fin 6) K S)
 (hB:∀i,f (B i)=Bq i)(p:O)(z:Fin 4→O)(hP:∀i,B i=p^i.2.val*centerMon z i.1)(hp:p^6+2*p^3+2=0)
 (s:Fin 4→ℤ)(hz:∀j,z j^2=z j+s j)(A:TapeInt)(h6:(6:K)≠0): ((chi16 A:ℤ):K)=residueChi Bq (f (centerEval p z A)) := by
  have H:=congrArg Matrix.trace (actual_center_matrix_reduction f B Bq hB p z hP hp s hz A)
  have HR:Matrix.trace ((Int.castRingHom K).mapMatrix (centerMat s A))=((Matrix.trace (centerMat s A):ℤ):K) := by simp [Matrix.trace,Matrix.diag,Int.cast_sum]
  rw [HR,actual_center_trace,Int.cast_mul,Int.cast_ofNat] at H
  change ((chi16 A:ℤ):K)=Matrix.trace (LinearMap.toMatrix Bq Bq (Algebra.lmul K S (f (centerEval p z A))))/6
  apply (eq_div_iff h6).2
  linear_combination H
lemma residueChi_eigen (Bq:Basis (Fin 16×Fin 6) K S)(ev:S→ₐ[K]K)(E:S)(hE:ev E=1)(heig:∀x:S,x*E=algebraMap K S (ev x)*E)(h6:(6:K)≠0):residueChi Bq E≠0 := by
 change Matrix.trace (LinearMap.toMatrix Bq Bq (Algebra.lmul K S E))/6 ≠0
 rw [lmul_eigen_trace Bq ev E hE heig]
 exact div_ne_zero one_ne_zero h6
#print axioms residueChi
#print axioms actual_chi_cast
#print axioms residueChi_eigen
end RR1296D4B2ActualResidueChiBinding

