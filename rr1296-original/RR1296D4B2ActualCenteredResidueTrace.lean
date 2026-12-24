import RR1296D4B2ActualCenteredResidueMat
namespace RR1296D4B2ActualCenteredResidueTrace
open RR1296D4B2ActualCenteredResidueMat RR1296D4B2ActualCenteredOrderBasis RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualCenteredTrace RR1296D4B2ActualNuRow AtlasMaskTensor Module Matrix
open scoped BigOperators
variable {K S O:Type*}[Field K][CommRing S][Algebra K S][CommRing O]
lemma lmul_eigen_trace (Bq:Basis (Fin 16×Fin 6) K S)(ev:S→ₐ[K]K)(E:S)(hE:ev E=1)(heig:∀x:S,x*E=algebraMap K S (ev x)*E) :
   Matrix.trace (LinearMap.toMatrix Bq Bq (Algebra.lmul K S E))=1 := by
  unfold Matrix.trace Matrix.diag
  simp only [LinearMap.toMatrix_apply]
  have H (i:Fin 16×Fin 6): Bq.repr (E*Bq i) i=ev (Bq i)*Bq.repr E i := by
    rw [mul_comm,heig,←Algebra.smul_def,map_smul,Finsupp.smul_apply,smul_eq_mul]
  change (∑ i:Fin 16×Fin 6,Bq.repr (E*Bq i) i)=1
  simp_rw [H,mul_comm (ev _) (Bq.repr E _)]
  have e:∑ i:Fin 16×Fin 6,ev (Bq.repr E i • Bq i)=ev E := by rw [←map_sum,Basis.sum_repr]
  simp only [map_smul,smul_eq_mul,hE] at e
  exact e
lemma chi16_degree_one (f:O→+*S)(B:Basis (Fin 16×Fin 6) ℤ O)(Bq:Basis (Fin 16×Fin 6) K S)
 (hB:∀i,f (B i)=Bq i)(p:O)(z:Fin 4→O)(hP:∀i,B i=p^i.2.val*centerMon z i.1)(hp:p^6+2*p^3+2=0)
 (s:Fin 4→ℤ)(hz:∀j,z j^2=z j+s j)(A:TapeInt)(ev:S→ₐ[K]K)(E:S)(hE:ev E=1)(heig:∀x:S,x*E=algebraMap K S (ev x)*E)
 (hAE:f (centerEval p z A)=E)(h6:(6:K)≠0): ((chi16 A:ℤ):K)=1/6 := by
  have H:=congrArg Matrix.trace (actual_center_matrix_reduction f B Bq hB p z hP hp s hz A)
  rw [hAE,lmul_eigen_trace Bq ev E hE heig] at H
  have HR:Matrix.trace ((Int.castRingHom K).mapMatrix (centerMat s A))=((Matrix.trace (centerMat s A):ℤ):K) := by simp [Matrix.trace,Matrix.diag,Int.cast_sum]
  rw [HR,actual_center_trace,Int.cast_mul,Int.cast_ofNat] at H
  apply (eq_div_iff h6).2
  linear_combination H
#print axioms lmul_eigen_trace
#print axioms chi16_degree_one
end RR1296D4B2ActualCenteredResidueTrace
