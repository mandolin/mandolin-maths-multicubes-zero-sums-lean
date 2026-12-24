import RR1296D4B2ActualGaussianPivotStep
import RR1296D4B2ActualRawPivotGood
import RR1296D4B2MasterRawWeier
import RR1296D4B2SourceLocalRatInv
namespace RR1296D4B2ActualPivotFieldReduction
open Matrix GammaActualKxLane RR1296D4B2MasterRawSixEval RR1296D4B2MasterFastRawMul RR1296D4B2MasterRawWeier RR1296D4B2ActualFixedRawAdj RR1296D4B2ActualRawPivotGood RR1296D4B2ActualGaussianPivotStep RR1296D4B2SourceLocalRatInv
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1500000
lemma emb_sourceInv (u i:K)(hu:u^3=2)(hi:i^2= -1)(a:Raw)(hn:sourceN a≠0):
 emb u i (sourceInv a)=(emb u i a)⁻¹:=by
 have e:sourceInv a=RR1296D4B2MasterRawWeier.rawScale (sourceN a)⁻¹ (sourceAdj a):=by
  funext k
  simp [sourceInv,RR1296D4B2MasterRawWeier.rawScale,div_eq_mul_inv,mul_comm]
 rw [e,emb_scale_rat,Rat.cast_inv,mul_comm,←div_eq_mul_inv]
 exact sourceAdj_inverse u i hu hi a (by exact_mod_cast hn)
lemma emb_fastMul (u i:K)(hu:u^3=2)(hi:i^2= -1)(a b:Raw):
 emb u i (fastMul a b)=emb u i a*emb u i b:=by rw [fastMul_raw,emb_mul u i hu hi]
variable {f n:Nat}
noncomputable def fieldM (u i:K)(M:RawM (f:=f) (n:=n)):Matrix (Fin f) (Fin n) K:=fun r c=>emb u i (M r c)
lemma actual_source_pivot_field (u i:K)(hu:u^3=2)(hi:i^2= -1)(M:RawM (f:=f) (n:=n))(t k:Fin f)(j:Fin n)
 (hn:sourceN (M k j)≠0):
 fieldM u i (rawPivot M t k j)=pivotStep (fieldM u i M) t k j:=by
 let A:=rawSwap M t k
 let B:=RR1296D4B2ActualRawPivotGood.rawScale A t j
 have hP:A t j=M k j:=by simp [A,rawSwap]
 have hN:sourceN (A t j)≠0:=by rw [hP];exact hn
 have EA:fieldM u i A=swapRows (fieldM u i M) t k:=rfl
 have EB:fieldM u i B=scaleRow (fieldM u i A) t (fieldM u i A t j)⁻¹:=by
  ext r c
  by_cases hr:r=t
  · simp only [fieldM,B,RR1296D4B2ActualRawPivotGood.rawScale,hr,if_true,scaleRow]
    rw [emb_fastMul u i hu hi,emb_sourceInv u i hu hi _ hN,mul_comm]
  · simp [fieldM,B,RR1296D4B2ActualRawPivotGood.rawScale,scaleRow,hr]
 have EC:fieldM u i (rawClear B t j)=clearColumn (fieldM u i B) t j:=by
  ext r c
  by_cases hr:r=t
  · simp [fieldM,rawClear,clearColumn,hr]
  · simp only [fieldM,rawClear,clearColumn,hr,if_false]
    rw [emb_sub,emb_fastMul u i hu hi]
 change fieldM u i (rawClear B t j)=_
 rw [EC,EB,EA]
 rfl
lemma sourcePivotField_nonzero (u i:K)(hu:u^3=2)(hi:i^2= -1)(a:Raw)(hn:sourceN a≠0):emb u i a≠0:=by
 intro hz
 have H:=sourceAdj_identity u i hu hi a
 rw [hz,zero_mul] at H
 exact hn (by exact_mod_cast H.symm)
#print axioms actual_source_pivot_field
#print axioms sourcePivotField_nonzero
end RR1296D4B2ActualPivotFieldReduction



