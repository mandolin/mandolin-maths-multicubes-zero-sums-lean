import RR1296D4B2MasterAllRowsMod
import RR1296D4B2MasterSourceDenUnits
import RR1296D4B2FullPhysicalSplit
import RR1296D4B2ActualPivotFourTrace
import RR1296D4B2ActualPivotFieldReduction
namespace RR1296D4B2ActualLabelFrozenRawMatrix
open Matrix Multicubes RR1296D3Bridge RR1296D4B2GeneralActiveRowOrder RR1296D4B2FullPhysicalSplit RR1296D4B2OldRowsFromCKernel RR1296D4B2ActualGeneralLabelShape RR1296D4B2MasterAllRows RR1296D4B2MasterAllRowsMod RR1296D4B2MasterSelectedColumns RR1296D4B2MasterSourceDenUnits RR1296D4B2MasterRawSixEval RR1296D4B2MasterModSample RR1296D4B2ActualRawPivotGood RR1296D4B2ActualPivotFourTrace RR1296D4B2ActualPivotFieldReduction RR1296D4B2SourceLocalRat
set_option maxHeartbeats 1600000
lemma selected_rows_bound (b:RRLabel)(g:Fin 9):
 rrSelectedRows b g≤rrBlockRows.getD g.val 0:=by
 have h0:(b.1 0).val≤1:=by omega
 have h1:(b.1 1).val≤1:=by omega
 have h2:(b.1 2).val≤1:=by omega
 have h3:(b.1 3).val≤1:=by omega
 have h4:(b.2 0).val≤2:=by omega
 have h5:(b.2 1).val≤2:=by omega
 have h6:(b.2 2).val≤2:=by omega
 have h7:(b.2 3).val≤2:=by omega
 fin_cases g <;> simp [rrSelectedRows,rrFixedSteps,rrBlockRows] <;> try omega
 unfold rrL rrH
 omega
def fdesc (b:RRLabel)(r:Fin (nfix b)):Nat×Nat:=(fixedDescriptors b).getD r.val (0,0)
lemma fdesc_mem (b:RRLabel)(r:Fin (nfix b)):fdesc b r∈fixedDescriptors b:=by
 unfold fdesc
 change ((fixedDescriptors b)[r.val]?).getD (0,0)∈fixedDescriptors b
 rw [List.getElem?_eq_getElem r.isLt]
 exact List.getElem_mem r.isLt
lemma fdesc_valid (b:RRLabel)(r:Fin (nfix b)):
 ∃g:Fin 9,(fdesc b r).1=g.val ∧ (fdesc b r).2<rrSelectedRows b g:=by
 obtain ⟨g,hg,hr⟩:=List.mem_flatMap.mp (fdesc_mem b r)
 obtain ⟨h,hh,he⟩:=List.mem_map.mp hr
 refine ⟨g,?_,?_⟩
 · exact (congrArg Prod.fst he).symm
 · rw [←he];exact List.mem_range.mp hh
def fgroup (b:RRLabel)(r:Fin (nfix b)):Fin 9:=⟨(fdesc b r).1,by obtain ⟨g,hg,_⟩:=fdesc_valid b r;rw [hg];exact g.isLt⟩
lemma fdesc_height (b:RRLabel)(r:Fin (nfix b)):
 (fdesc b r).2<rrBlockRows.getD (fgroup b r).val 0:=by
 obtain ⟨g,hg,hh⟩:=fdesc_valid b r
 have H:=selected_rows_bound b g
 have E:fgroup b r=g:=Fin.ext hg
 rw [E];exact lt_of_lt_of_le hh H
lemma fdesc_read (b:RRLabel)(r:Fin (nfix b)):
 (rrChartRows b).getD (fixedIndex b r).val (0,0)=fdesc b r:=by
 rw [full_descriptor_append]
 change ((fixedDescriptors b++activeDescriptors)[r.val]?).getD (0,0)=((fixedDescriptors b)[r.val]?).getD (0,0)
 rw [List.getElem?_append_left r.isLt]
noncomputable def frozenRawMatrix (b:RRLabel):RawM (f:=nfix b) (n:=rankWidth b):=
 fun r j=>wholeRaw (fgroup b r).val (fdesc b r).2 (masterIndex b (fgroup b r) (cCol b j))
lemma frozenRawMatrix_good (b:RRLabel)(r:Fin (nfix b))(j:Fin (rankWidth b)):
 goodRaw (frozenRawMatrix b r j):=by
 intro k
 have H:=actual_selected_den b (fgroup b r) (fdesc b r).2 (fdesc_height b r) (cCol b j) k
 unfold good frozenRawMatrix
 intro hz
 have hd:= (ZMod.natCast_eq_zero_iff _ 100049).mp hz
 have hp:100049∣Nat.gcd (wholeRaw (fgroup b r).val (fdesc b r).2 (masterIndex b (fgroup b r) (cCol b j)) k).den 100049:=Nat.dvd_gcd hd (dvd_refl _)
 rw [H] at hp
 omega
variable {K:Type*}[Field K][CharZero K]
lemma frozenRawMatrix_field (u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Fin 4→K)(b:RRLabel)(r:Fin (nfix b))(j:Fin (rankWidth b)):
 fieldM u i (frozenRawMatrix b) r j=rrChartMatrix u i x y b (fixedIndex b r) (cCol b j):=by
 change emb u i (wholeRaw (fgroup b r).val (fdesc b r).2 (masterIndex b (fgroup b r) (cCol b j)))=_
 rw [actual_selected_frozen_raw_entry u i hu hi b (fgroup b r) _ (fdesc_height b r)]
 unfold rrChartMatrix
 rw [fdesc_read]
 unfold rrChartEntry
 have hg:(fdesc b r).1<9:=(fgroup b r).isLt
 rw [dif_pos hg]
 rfl
lemma frozenRawMatrix_mod (x y:Fin 4→Sample)(b:RRLabel)(r:Fin (nfix b))(j:Fin (rankWidth b)):
 scalarM (frozenRawMatrix b) r j=rrChartMatrix (42704:Sample) 17682 x y b (fixedIndex b r) (cCol b j):=by
 change modRaw (wholeRaw (fgroup b r).val (fdesc b r).2 (masterIndex b (fgroup b r) (cCol b j)))=_
 rw [actual_selected_frozen_mod_C b (fgroup b r) _ (fdesc_height b r)]
 unfold rrChartMatrix
 rw [fdesc_read]
 unfold rrChartEntry
 have hg:(fdesc b r).1<9:=(fgroup b r).isLt
 rw [dif_pos hg]
 rfl
#print axioms frozenRawMatrix_good
#print axioms frozenRawMatrix_field
#print axioms frozenRawMatrix_mod
end RR1296D4B2ActualLabelFrozenRawMatrix

