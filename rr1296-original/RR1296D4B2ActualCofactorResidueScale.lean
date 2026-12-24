import RR1296D4B2ActualResidueAdjScale
import RR1296D4B2ActualCofactorAdjugate
namespace RR1296D4B2ActualCofactorResidueScale
open RR1296D4B2ActualResidueAdjScale RR1296D4B2ActualCenteredResidueMat RR1296D4B2ActualCenteredOrderBasis RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualIntegralAdjUnique Module Matrix AtlasMaskTensor
variable {O S K:Type*}[CommRing O][CommRing S][Field K][Algebra K S]
lemma actual_C_residue_scale (f:O→+*S)(B:Basis (Fin 16×Fin 6) ℤ O)(Bq:Basis (Fin 16×Fin 6) K S)
 (hB:∀i,f (B i)=Bq i)(p:O)(z:Fin 4→O)(hP:∀i,B i=p^i.2.val*centerMon z i.1)(hp:p^6+2*p^3+2=0)
 (s:Fin 4→ℤ)(hz:∀j,z j^2=z j+s j)(U A:TapeInt)
 (hCInt:B.equivFun (centerEval p z A)=(mulMat B (centerEval p z U)).adjugate *ᵥ B.equivFun 1)
 (ev:S→ₐ[K]K)(E:S)(hE:ev E=1)(heig:∀ x:S,x*E=algebraMap K S (ev x)*E)
 (hrange:∀ x:S,ev x=0↔∃ y:S,x=f (centerEval p z U)*y)(h6:(6:K)≠0):
 ∃ c:K,c≠0 ∧ f (centerEval p z A)=algebraMap K S c*E := by
 have HM: (Int.castRingHom K).mapMatrix (mulMat B (centerEval p z U))=residueMat Bq (f (centerEval p z U)) := by
   rw [mulMat,←centerMat_lmul B p z hP hp s hz U]
   exact actual_center_matrix_reduction f B Bq hB p z hP hp s hz U
 have H1:=actual_coordinate_reduction f B Bq hB (B.equivFun (centerEval p z A))
 rw [B.equivFun.symm_apply_apply] at H1
 have H2:=actual_coordinate_reduction f B Bq hB (B.equivFun 1)
 rw [B.equivFun.symm_apply_apply,map_one] at H2
 have hq:=congrArg (fun v:(Fin 16×Fin 6)→ℤ=>fun i=>(v i:K)) hCInt
 rw [←H1] at hq
 have H3:=funext (RingHom.map_mulVec (Int.castRingHom K) (mulMat B (centerEval p z U)).adjugate (B.equivFun 1))
 change _=(Int.castRingHom K).mapMatrix (mulMat B (centerEval p z U)).adjugate *ᵥ _ at H3
 rw [RingHom.map_adjugate,HM] at H3
 change (fun i=>(((mulMat B (centerEval p z U)).adjugate *ᵥ B.equivFun 1) i:K))=(residueMat Bq (f (centerEval p z U))).adjugate *ᵥ (fun i=>(B.equivFun 1 i:K)) at H3
 rw [←H2] at H3
 have H4:=hq.trans H3
 obtain ⟨c,hc,hscale⟩:=residueMat_adj_scale Bq (f (centerEval p z U)) E ev hE heig hrange h6
 refine ⟨c,hc,Bq.equivFun.injective (H4.trans hscale)⟩
#print axioms actual_C_residue_scale
end RR1296D4B2ActualCofactorResidueScale

