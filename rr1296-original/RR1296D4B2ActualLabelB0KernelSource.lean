import RR1296D4B2ActualLabelFrozenRawMatrix
import RR1296D4B2ActualLabelBasisScale
namespace RR1296D4B2ActualLabelB0KernelSource
open RR1296D4B2ActualSourcePhysicalBasis Matrix Multicubes RR1296D4B2GeneralActiveRowOrder RR1296D4B2FullPhysicalSplit RR1296D4B2OldRowsFromCKernel RR1296D4B2ActualGeneralLabelShape RR1296D4B2MasterRawSixEval RR1296D4B2ActualPivotFieldReduction RR1296D4B2ActualLabelFrozenRawMatrix RR1296D4B2ActualLabelBasisScale
set_option maxHeartbeats 1500000
lemma active_descriptor_ge9 (r:Fin 18):9≤(activeDescriptors.getD r.val (0,0)).1:=by
 revert r
 decide +kernel
lemma fixedIndex_covers (b:RRLabel)(r:Fin (rrRowCount (rrN b)))
 (h:((rrChartRows b).getD r.val (0,0)).1<9):
 ∃j:Fin (nfix b),fixedIndex b j=r:=by
 have hsmall:r.val<nfix b:=by
  by_contra hn
  have H:nfix b+18=rrRowCount (rrN b):=fixed_descriptor_length b
  have Hn:(fixedDescriptors b).length=nfix b:=rfl
  let j:Fin 18:=⟨r.val-nfix b,by have hr:=r.isLt;omega⟩
  have E:(rrChartRows b).getD r.val (0,0)=activeDescriptors.getD j.val (0,0):=by
   rw [full_descriptor_append]
   change ((fixedDescriptors b++activeDescriptors)[r.val]?).getD (0,0)=(activeDescriptors[j.val]?).getD (0,0)
   rw [List.getElem?_append_right (by omega)]
  rw [E] at h
  exact (not_lt_of_ge (active_descriptor_ge9 j)) h
 exact ⟨⟨r.val,hsmall⟩,rfl⟩
variable {K:Type*}[Field K][CharZero K]
lemma source_fixed_hC (u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Fin 4→K)(b:RRLabel)(B:Fin (rankWidth b)→Fin 24→Raw)
 (h:fieldM u i (frozenRawMatrix b)*rawBasisEval u i B=0):
 ∀r:Fin (rrRowCount (rrN b)),((rrChartRows b).getD r.val (0,0)).1<9→∀k:Fin 24,
 ∑j:Fin (rankWidth b),rrChartMatrix u i x y b r (cCol b j)*emb u i (B j k)=0:=by
 intro r hr k
 obtain ⟨t,rfl⟩:=fixedIndex_covers b r hr
 have H:=congrFun (congrFun h t) k
 simp only [Matrix.mul_apply,Matrix.zero_apply] at H
 exact (Finset.sum_congr rfl (fun j _=>by rw [frozenRawMatrix_field u i hu hi x y b t j];rfl)).symm.trans H
theorem source_frozen_B0_oldRows (u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Fin 4→K)(b:RRLabel)(B:Fin (rankWidth b)→Fin 24→Raw)
 (h:fieldM u i (frozenRawMatrix b)*rawBasisEval u i B=0):
 ∀k:Fin 24,GammaActualAllFixedNat.OldRows u i (tagOfLabel b) (AtlasD6SourceCell.generalAB (AtlasD6SourceCell.labelRank (tagOfLabel b)))
 (fun j=>GammaActualFixedBasis.fixedEval u i (AtlasD6SourceCell.generalBasis (AtlasD6SourceCell.labelRank (tagOfLabel b)) (sourceLabelBasis b B)) j k):=
 actual_source_label_oldRows u i x y b B (source_fixed_hC u i hu hi x y b B h)
#print axioms source_fixed_hC
#print axioms source_frozen_B0_oldRows
end RR1296D4B2ActualLabelB0KernelSource



