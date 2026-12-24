import RR1296D4B2ActualActiveFullPhysicalProjection
import RR1296D4B2FullLeadingZero
namespace RR1296D4B2FullPhysicalSplit
open Matrix Multicubes AtlasD6SourceCell RR1296D4B2GeneralActiveRowOrder RR1296D4B2ActualGeneralLabelShape RR1296D4B2OldRowsFromCKernel RR1296D4B2FullPhysicalCScale RR1296D4B2ActualActiveFullPhysicalProjection RR1296D4B2FullLeadingZero
variable {K:Type*}[Field K]
set_option maxHeartbeats 1200000
abbrev nfix (b:RRLabel):Nat:=(fixedDescriptors b).length
abbrev ncol (b:RRLabel):Nat:=(labelRank (tagOfLabel b)+4)+(labelRank (tagOfLabel b)+2)+labelRank (tagOfLabel b)
def rowSplit (b:RRLabel):Fin (nfix b)⊕Fin 18≃Fin (rrRowCount (rrN b)):=
 finSumFinEquiv.trans (finCongr (fixed_descriptor_length b))
lemma column_total (b:RRLabel):rrRowCount (rrN b)+6=ncol b:=by
 unfold ncol
 rw [actual_general_label_monomial_count]
 unfold rrRowCount rrColumnCount
 have H:=actual_tag_n_bounds b
 rw [actual_tag_n] at H
 omega
def colSplit (b:RRLabel):(Fin (nfix b)⊕Fin 18)⊕Fin 6≃Fin (ncol b):=
 (Equiv.sumCongr (rowSplit b) (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (column_total b)))
def leadingC (b:RRLabel)(j:Fin (rrRowCount (rrN b))):Fin (rrColumnCount (rrN b)):=
 ⟨j.val,by
  have H:=actual_tag_n_bounds b
  rw [actual_tag_n] at H
  have hj:=j.isLt
  unfold rrRowCount at hj
  unfold rrColumnCount
  omega⟩
def fixedIndex (b:RRLabel)(j:Fin (nfix b)):Fin (rrRowCount (rrN b)):=
 ⟨j.val,by have H:=fixed_descriptor_length b;have hj:j.val<(fixedDescriptors b).length:=j.isLt;omega⟩
lemma rowSplit_inl (b:RRLabel)(j:Fin (nfix b)):rowSplit b (.inl j)=fixedIndex b j:=rfl
lemma rowSplit_inr (b:RRLabel)(j:Fin 18):rowSplit b (.inr j)=activeIndex b j:=rfl
lemma colSplit_leading (b:RRLabel)(j:Fin (nfix b)⊕Fin 18):cColAB b (colSplit b (.inl j))=leadingC b (rowSplit b j):=rfl
noncomputable def actualFixedFull (u i:K)(x y:Fin 4→K)(b:RRLabel):Matrix (Fin (nfix b)) (Fin (ncol b)) K:=
 (fullPhysical u i x y b).submatrix (fixedIndex b) (cColAB b)
noncomputable def actualActiveFull (u i:K)(x y:Fin 4→K)(b:RRLabel):Matrix (Fin 18) (Fin (ncol b)) K:=
 (fullPhysical u i x y b).submatrix (activeIndex b) (cColAB b)
lemma actualFull_split (u i:K)(x y:Fin 4→K)(b:RRLabel):
 fullRows (actualFixedFull u i x y b) (actualActiveFull u i x y b)=
 (fullPhysical u i x y b).submatrix (rowSplit b) (cColAB b):=by
 ext r c
 cases r <;> rfl
lemma actualFull_split_leading (u i:K)(x y:Fin 4→K)(b:RRLabel)(h2:(2:K)≠0)(hy:y 3+2≠0)
 (hd:((rrChartMatrix u i x y b).submatrix id (leadingC b)).det≠0):
 ((fullRows (actualFixedFull u i x y b) (actualActiveFull u i x y b)).submatrix id (fun j=>colSplit b (.inl j))).det≠0:=by
 have H:=fullPhysical_leading_nonzero u i x y b h2 hy (leadingC b) hd
 have HH:((fullRows (actualFixedFull u i x y b) (actualActiveFull u i x y b)).submatrix id (fun j=>colSplit b (.inl j)))=
  ((fullPhysical u i x y b).submatrix id (leadingC b)).submatrix (rowSplit b) (rowSplit b):=by
  rw [actualFull_split]
  ext r c
  simp [Matrix.submatrix,colSplit_leading]
 rw [HH,Matrix.det_submatrix_equiv_self]
 exact H
#print axioms actualFull_split
#print axioms actualFull_split_leading
end RR1296D4B2FullPhysicalSplit

