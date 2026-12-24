import RR1296D4B2ActualLabelB0KernelSource
import RR1296D4B2ActualRawSourceScan
import RR1296D4B2ActualPrefixScanner
namespace RR1296D4B2ActualLabelB0FullSource
open Matrix Multicubes RR1296D4B2GeneralActiveRowOrder RR1296D4B2FullPhysicalSplit RR1296D4B2OldRowsFromCKernel RR1296D4B2ActualGeneralLabelShape RR1296D4B2MasterRawSixEval RR1296D4B2MasterModSample RR1296D4B2ActualRawPivotGood RR1296D4B2ActualPivotFourTrace RR1296D4B2ActualPivotFieldReduction RR1296D4B2ActualLabelFrozenRawMatrix RR1296D4B2ActualRawSourceScan RR1296D4B2ActualPrefixScanner RR1296D4B2ActualFixedPrefixRank RR1296D4B2ActualLabelBasisScale RR1296D4B2ActualLabelB0KernelSource
set_option maxHeartbeats 1600000
def leadRow (b:RRLabel):Fin (nfix b+18)≃Fin (rrRowCount (rrN b)):=finCongr (fixed_descriptor_length b)
def leadCol (b:RRLabel)(j:Fin (nfix b+18)):Fin (rankWidth b):=
 ⟨j.val,by have H:nfix b+18=rrRowCount (rrN b):=fixed_descriptor_length b;have H2:=column_total b;change rrRowCount (rrN b)+6=rankWidth b at H2;omega⟩
lemma leadCol_C (b:RRLabel)(j:Fin (nfix b+18)):
 cCol b (leadCol b j)=leadingC b (leadRow b j):=rfl
noncomputable def leadSample (x y:Fin 4→Sample)(b:RRLabel):Matrix (Fin (nfix b+18)) (Fin (nfix b+18)) Sample:=
 fun r j=>rrChartMatrix (42704:Sample) 17682 x y b (leadRow b r) (cCol b (leadCol b j))
lemma leadSample_nonzero (x y:Fin 4→Sample)(b:RRLabel)
 (h:((rrChartMatrix (42704:Sample) 17682 x y b).submatrix id (leadingC b)).det≠0):
 (leadSample x y b).det≠0:=by
 have E:leadSample x y b=((rrChartMatrix (42704:Sample) 17682 x y b).submatrix id (leadingC b)).submatrix (leadRow b) (leadRow b):=by
  ext r j
  simp [leadSample,Matrix.submatrix,leadCol_C]
 rw [E,Matrix.det_submatrix_equiv_self]
 exact h
lemma leading_fixed_projection (x y:Fin 4→Sample)(b:RRLabel):
 restrictCols (scalarM (frozenRawMatrix b)) (leadCol b)=fixedPrefix (leadSample x y b):=by
 ext r j
 change scalarM (frozenRawMatrix b) r (leadCol b j)=rrChartMatrix (42704:Sample) 17682 x y b (leadRow b (r.castAdd 18)) (cCol b (leadCol b j))
 rw [frozenRawMatrix_mod]
 rfl
lemma actual_label_scan_complete (x y:Fin 4→Sample)(b:RRLabel)(R:RawM (f:=nfix b) (n:=rankWidth b))
 (piv done:List (Fin (rankWidth b)))(h:SourceScan (frozenRawMatrix b) R piv done)
 (hC:((rrChartMatrix (42704:Sample) 17682 x y b).submatrix id (leadingC b)).det≠0)
 (hP:∀j∈piv,∃k,leadCol b k=j)(hD:piv.length=nfix b ∨ ∀k:Fin (nfix b+18),leadCol b k∈done)(hL:piv.length≤nfix b):
 piv.length=nfix b:=by
 rcases hD with hDone|hD
 · exact hDone
 apply scan_prefix_exhausted_full (scalarM (frozenRawMatrix b)) (scalarM R) piv done
   (sourceScan_certificate _ _ _ _ h (frozenRawMatrix_good b)).2 (leadCol b) hP _ hD hL
 rw [leading_fixed_projection x y b]
 exact full_leading_fixed_prefix_surjective _ (leadSample_nonzero x y b hC)
variable {K:Type*}[Field K][CharZero K]
lemma actual_source_B0_all_fields (u i:K)(hu:u^3=2)(hi:i^2= -1)
 (x y:Fin 4→Sample)(b:RRLabel)(R:RawM (f:=nfix b) (n:=rankWidth b))
 (piv done:List (Fin (rankWidth b)))(h:SourceScan (frozenRawMatrix b) R piv done)
 (hC:((rrChartMatrix (42704:Sample) 17682 x y b).submatrix id (leadingC b)).det≠0)
 (hP:∀j∈piv,∃k,leadCol b k=j)(hD:piv.length=nfix b ∨ ∀k:Fin (nfix b+18),leadCol b k∈done)(hL:piv.length≤nfix b)
 (S:Fin (nfix b)⊕Fin 24≃Fin (rankWidth b))
 (hS:∀k:Fin (nfix b),S (.inl k)=piv[k.val]'(by have H:=actual_label_scan_complete x y b R piv done h hC hP hD hL;omega)):
 fieldM u i (frozenRawMatrix b)*sourceRawBasisMatrix u i S R=0:=by
 exact sourceRawBasis_kernel u i hu hi S (frozenRawMatrix b) R piv done h (frozenRawMatrix_good b)
  (actual_label_scan_complete x y b R piv done h hC hP hD hL) hS
theorem actual_source_T_oldRows_all_fields (u i:K)(hu:u^3=2)(hi:i^2= -1)(xx yy:Fin 4→K)
 (x y:Fin 4→Sample)(b:RRLabel)(R:RawM (f:=nfix b) (n:=rankWidth b))
 (piv done:List (Fin (rankWidth b)))(h:SourceScan (frozenRawMatrix b) R piv done)
 (hC:((rrChartMatrix (42704:Sample) 17682 x y b).submatrix id (leadingC b)).det≠0)
 (hP:∀j∈piv,∃k,leadCol b k=j)(hD:piv.length=nfix b ∨ ∀k:Fin (nfix b+18),leadCol b k∈done)(hL:piv.length≤nfix b)
 (S:Fin (nfix b)⊕Fin 24≃Fin (rankWidth b))
 (hS:∀k:Fin (nfix b),S (.inl k)=piv[k.val]'(by have H:=actual_label_scan_complete x y b R piv done h hC hP hD hL;omega)):
 ∀k:Fin 24,GammaActualAllFixedNat.OldRows u i (tagOfLabel b) (AtlasD6SourceCell.generalAB (AtlasD6SourceCell.labelRank (tagOfLabel b)))
 (fun j=>GammaActualFixedBasis.fixedEval u i (AtlasD6SourceCell.generalBasis (AtlasD6SourceCell.labelRank (tagOfLabel b)) (sourceLabelBasis b (sourceRawBasis S R))) j k):=
 source_frozen_B0_oldRows u i hu hi xx yy b (sourceRawBasis S R)
  (actual_source_B0_all_fields u i hu hi x y b R piv done h hC hP hD hL S hS)
#print axioms actual_label_scan_complete
#print axioms actual_source_B0_all_fields
#print axioms actual_source_T_oldRows_all_fields
end RR1296D4B2ActualLabelB0FullSource



