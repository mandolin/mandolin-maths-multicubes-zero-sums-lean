import RR1296D4B2AuditPLUActualSource
import RR1296D4B2ActualLabelB0KernelSource
namespace RR1296D4B2AuditLabelRankBoundary
open Multicubes RR1296D4B2ActualGeneralLabelShape RR1296D4B2GeneralActiveRowOrder RR1296D4B2FullPhysicalSplit RR1296D4B2OldRowsFromCKernel RR1296D4B2AuditPLUTrace RR1296D4B2ActualRawSourceScan RR1296D4B2ActualLabelFrozenRawMatrix RR1296D4B2ActualLabelBasisScale RR1296D4B2ActualLabelB0KernelSource
lemma fixed_count (b:RRLabel):nfix b+27=3*rrN b:=by
 have H:=actual_tag_n_bounds b
 rw [actual_tag_n] at H
 have F:nfix b+18=rrRowCount (rrN b):=fixed_descriptor_length b
 unfold rrRowCount at F
 omega
lemma fixed_le42 (b:RRLabel):nfix b≤42:=by
 have H:=actual_tag_n_bounds b
 rw [actual_tag_n] at H
 have F:=fixed_count b
 omega
lemma fixed_width (b:RRLabel):nfix b+24=rankWidth b:=by
 have F:nfix b+18=rrRowCount (rrN b):=fixed_descriptor_length b
 have C:rrRowCount (rrN b)+6=rankWidth b:=column_total b
 omega
lemma width_pos (b:RRLabel):0<rankWidth b:=by have H:=fixed_width b;omega
lemma universal_radix_bound (b:RRLabel):nfix b*nfix b*100049*100049<2^45:=by
 have h:=fixed_le42 b
 have h2:=Nat.mul_le_mul h h
 calc
  _≤42*42*100049*100049:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  _<_:=by decide
def zeroLabel:RRLabel:=(fun _=>0,fun _=>0)
lemma fzero_weight (b:RRLabel)(hz:nfix b=0):rrWeight b=0:=by
 have h:=fixed_count b
 unfold rrN at h
 omega
lemma zero_unique (b:RRLabel):nfix b=0↔b=zeroLabel:=by
 constructor
 · intro hz
   have hW:=fzero_weight b hz
   simp [rrWeight,Fin.sum_univ_four] at hW
   apply Prod.ext
   · funext j
     fin_cases j <;> apply Fin.ext <;> simp [zeroLabel] <;> omega
   · funext j
     fin_cases j <;> apply Fin.ext <;> simp [zeroLabel] <;> omega
 · intro h;rw[h];decide
def zeroSplit (b:RRLabel):Fin (nfix b)⊕Fin 24≃Fin (rankWidth b):=
 finSumFinEquiv.trans (finCongr (fixed_width b))
lemma zero_keep (b:RRLabel)(hz:nfix b=0)(j:Fin 24):(zeroSplit b (.inr j)).val=j.val:=by
 change nfix b+j.val=j.val
 omega
variable {K:Type*}[Field K][CharZero K]
theorem zero_fixed_source_T (u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Fin 4→K)(b:RRLabel)(hz:nfix b=0):
 ∃S:Fin (nfix b)⊕Fin 24≃Fin (rankWidth b),∃R,
  FirstSourceScan (frozenRawMatrix b) R [] [] ∧
  (∀j:Fin 24,(S (.inr j)).val=j.val)∧
  (∀c:Fin 24,GammaActualAllFixedNat.OldRows u i (tagOfLabel b)
   (AtlasD6SourceCell.generalAB (AtlasD6SourceCell.labelRank (tagOfLabel b)))
   (fun j=>GammaActualFixedBasis.fixedEval u i
    (AtlasD6SourceCell.generalBasis (AtlasD6SourceCell.labelRank (tagOfLabel b))
     (sourceLabelBasis b (sourceRawBasis S R))) j c)):=by
 refine ⟨zeroSplit b,frozenRawMatrix b,FirstSourceScan.nil,zero_keep b hz,?_⟩
 apply source_frozen_B0_oldRows u i hu hi x y b
 exact sourceRawBasis_kernel u i hu hi (zeroSplit b) (frozenRawMatrix b) (frozenRawMatrix b) [] [] SourceScan.nil (frozenRawMatrix_good b)
  (by simp [hz]) (by intro k;have h:=k.isLt;omega)
#print axioms fixed_count
#print axioms fixed_le42
#print axioms fixed_width
#print axioms universal_radix_bound
#print axioms zero_unique
#print axioms zero_fixed_source_T
end RR1296D4B2AuditLabelRankBoundary
