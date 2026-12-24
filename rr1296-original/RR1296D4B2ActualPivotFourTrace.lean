import RR1296D4B2ActualPivotScalarReduction
import RR1296D4B2ActualGaussianScanner
namespace RR1296D4B2ActualPivotFourTrace
open Matrix RR1296D4B2MasterModSample RR1296D4B2MasterRawSixEval RR1296D4B2MasterFastRawMul
open RR1296D4B2ActualFixedRawAdj RR1296D4B2ActualRawPivotGood RR1296D4B2ActualPivotScalarReduction RR1296D4B2PivotAuditNormFactors
open RR1296D4B2ActualGaussianPivotStep RR1296D4B2ActualGaussianScanner
set_option maxHeartbeats 1800000
def fourGood (a:Raw):Prop:=
 lin (scaled (reduceRaw a) I)≠0 ∧ (qx (scaled (reduceRaw a) I)≠0∨qy (scaled (reduceRaw a) I)≠0) ∧
 lin (scaled (reduceRaw a) (-I))≠0 ∧ (qx (scaled (reduceRaw a) (-I))≠0∨qy (scaled (reduceRaw a) (-I))≠0)
lemma fourGood_norm (a:Raw)(h:fourGood a):srcN (reduceRaw a)≠0:=
 four_factors_norm_nonzero _ h.1 h.2.1 h.2.2.1 h.2.2.2
lemma fourGood_scalar (a:Raw)(h:fourGood a):modRaw a≠0:=by
 have H:lin (scaled (reduceRaw a) I)=modRaw a:=by simp [lin,scaled,reduceRaw,modRaw,I,U];ring
 rw [←H]
 exact h.1
variable {f n:Nat}
def scalarM (M:RawM (f:=f) (n:=n)):Matrix (Fin f) (Fin n) Sample:=fun r c=>modRaw (M r c)
lemma source_four_pivot_good (M:RawM (f:=f) (n:=n))(t k:Fin f)(j:Fin n)(hM:∀r c,goodRaw (M r c))(h:fourGood (M k j)):
 ∀r c,goodRaw (rawPivot M t k j r c):=
 source_actual_pivot_good M t k j hM (fourGood_norm _ h)
lemma actual_source_pivot_scalar (M:RawM (f:=f) (n:=n))(t k:Fin f)(j:Fin n)(hM:∀r c,goodRaw (M r c))(h:fourGood (M k j)):
 scalarM (rawPivot M t k j)=pivotStep (scalarM M) t k j:=by
 let A:=rawSwap M t k
 let B:=rawScale A t j
 have hA:∀r c,goodRaw (A r c):=by intro r c;exact hM ((Equiv.swap t k) r) c
 have hP:A t j=M k j:=by simp [A,rawSwap]
 have hN:srcN (reduceRaw (A t j))≠0:=by rw [hP];exact fourGood_norm _ h
 have hInv:=sourceInv_good (A t j) (hA t j) hN
 have hB:∀r c,goodRaw (B r c):=by
  intro r c
  by_cases hr:r=t
  · simpa only [B,rawScale,if_pos hr] using goodRaw_mul _ _ (hA r c) hInv
  · simpa only [B,rawScale,if_neg hr] using hA r c
 have EA:scalarM A=swapRows (scalarM M) t k:=rfl
 have EB:scalarM B=scaleRow (scalarM A) t (scalarM A t j)⁻¹:=by
  ext r c
  by_cases hr:r=t
  · simp only [scalarM,B,rawScale,hr,if_true,scaleRow]
    rw [modRaw_mul _ _ (hA t c) hInv,modRaw_sourceInv _ (hA t j) hN,mul_comm]
  · simp [scalarM,B,rawScale,scaleRow,hr]
 have EC:scalarM (rawClear B t j)=clearColumn (scalarM B) t j:=by
  ext r c
  by_cases hr:r=t
  · simp [scalarM,rawClear,clearColumn,hr]
  · simp only [scalarM,rawClear,clearColumn,hr,if_false]
    rw [modRaw_sub _ _ (hB r c) (goodRaw_mul _ _ (hB r j) (hB t c)),modRaw_mul _ _ (hB r j) (hB t c)]
 change scalarM (rawClear B t j)=_
 rw [EC,EB,EA]
 rfl
#print axioms source_four_pivot_good
#print axioms actual_source_pivot_scalar
end RR1296D4B2ActualPivotFourTrace


