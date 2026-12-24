import RR1296D4B2ActualCenteredOrderBasis
import RR1296D4B2ActualCenteredTrace
namespace RR1296D4B2ActualCenteredResidueMat
open RR1296D4B2ActualCenteredOrderBasis RR1296D4B2ActualCenteredOrderMul AtlasMaskTensor Module Matrix
open scoped BigOperators
variable {K S O:Type*}[Field K][CommRing S][Algebra K S][CommRing O]
lemma actual_coordinate_reduction (f:O→+*S)(B:Basis (Fin 16×Fin 6) ℤ O)(Bq:Basis (Fin 16×Fin 6) K S)
 (hB:∀i,f (B i)=Bq i)(a:Fin 16×Fin 6→ℤ):
    Bq.equivFun (f (B.equivFun.symm a))=fun i=>(a i:K) := by
  suffices H:f (B.equivFun.symm a)=Bq.equivFun.symm (fun i=>(a i:K)) by rw [H,Bq.equivFun.apply_symm_apply]
  rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,map_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [zsmul_eq_mul,map_mul,map_intCast,hB,Algebra.smul_def,map_intCast]
lemma actual_center_matrix_reduction (f:O→+*S)(B:Basis (Fin 16×Fin 6) ℤ O)(Bq:Basis (Fin 16×Fin 6) K S)
 (hB:∀i,f (B i)=Bq i)(p:O)(z:Fin 4→O)(hP:∀i,B i=p^i.2.val*centerMon z i.1)(hp:p^6+2*p^3+2=0)
 (s:Fin 4→ℤ)(hz:∀j,z j^2=z j+s j)(A:TapeInt):
 (Int.castRingHom K).mapMatrix (centerMat s A)= LinearMap.toMatrix Bq Bq (Algebra.lmul K S (f (centerEval p z A))) := by
  ext i j
  rw [centerMat_lmul B p z hP hp s hz]
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,LinearMap.toMatrix_apply]
  change ((B.repr (centerEval p z A*B j) i:ℤ):K)= Bq.repr (f (centerEval p z A)*Bq j) i
  have E:=congrFun (actual_coordinate_reduction f B Bq hB (B.equivFun (centerEval p z A*B j))) i
  rw [B.equivFun.symm_apply_apply] at E
  simpa only [map_mul,hB,Basis.equivFun_apply] using E.symm
#print axioms actual_coordinate_reduction
#print axioms actual_center_matrix_reduction
end RR1296D4B2ActualCenteredResidueMat
