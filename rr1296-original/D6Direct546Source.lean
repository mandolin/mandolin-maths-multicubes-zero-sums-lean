import D6Direct543Source
import D6Direct528SourceAll
import D6Direct524OriginalDense
import D6Direct525OriginalDense
import D6Direct542SourceAll
import D6RankListPermutationCore
import D6DirectOriginalDenseCore
import D6Direct546Data
namespace D6Direct546Source
open D6Direct546Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label546 : RRLabel := labelLinear (546:Fin 1296)
theorem label546_flags : (List.finRange 4).map (fun j => (label546.1 j).val)=flags := by decide +kernel
theorem label546_trits : (List.finRange 4).map (fun j => (label546.2 j).val)=trits := by decide +kernel
theorem label546_back : (RR1296OriginalLabelInverse.code label546).val=546 := by decide +kernel
theorem label546_n : rrN label546=16 := by decide +kernel
theorem label546_rowCount : nfixSource label546=21 := by decide +kernel
theorem label546_colCount : rrColumnCount (rrN label546)=45 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label546 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label546) := by decide +kernel
theorem denom_source (r:Fin 21) :
  rowDen[r.val]?.getD 0=RR1296RawMotherExtract.denominator
    (rowDescriptor[r.val]?.getD (0,0)).1 (rowDescriptor[r.val]?.getD (0,0)).2 := by
  revert r; decide +kernel
theorem denom_nonzero (r:Fin 21) : rowDen[r.val]?.getD 0≠0 := by
  revert r; decide +kernel
def fastColumn (g j:Nat) : Nat :=
  let m := mon[j]?.getD (0,0)
  let shift := if g=1 then 7 else 0
  m.1+shift+(if m.2=0 then 0 else if m.2=1 then 24 else 46)
theorem fast_col1 (j:Fin 45) : fastColumn 1 j.val=masterIndex 546 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 45) : fastColumn 0 j.val=masterIndex 546 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 45) : fastColumn g j.val=masterIndex 546 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 546 g j.val=masterIndex 546 0 j.val := by
      unfold masterIndex adjustedMonomial
      simp [h]
    exact A.trans ((fast_col0 j).trans B.symm)
def sourceRow (r j:Nat) : Six Int :=
  let d := rowDescriptor[r]?.getD (0,0)
  let c := fastColumn d.1 j
  let f := RR1296RawMotherExtract.numerator d.1 d.2 c
  ⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩
theorem weight_source (j:Fin 45) :
    weightAt j.val=(2:Int)^(mon[j.val]?.getD (0,0)).1*32^(mon[j.val]?.getD (0,0)).2 := by
  revert j;decide +kernel
#print axioms label546_flags
#print axioms label546_trits
#print axioms label546_back
#print axioms label546_n
#print axioms label546_rowCount
#print axioms label546_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
open D6RankListPermutationCore
def perm (r:Nat):Nat:=if r<11 then r else if r=11 then 19 else if r=12 then 20 else r-2
theorem perm_lt (r:Nat)(hr:r<21):perm r<21:=by unfold perm;split <;> (try split) <;> (try split) <;> omega
theorem perm_range:((List.range 21).map perm).Perm (List.range 21):=by decide +kernel
theorem perm_inj (r c:Nat)(hr:r<21)(hc:c<21)(H:perm r=perm c):r=c:=by unfold perm at H;split at H <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> omega
theorem desc_old (r:Fin 21):r.val≠11∧r.val≠12→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct543Data.rowDescriptor[perm r.val]?.getD (0,0)):=by revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<21)(h:r≠11∧r≠12):sourceRow r j=D6Direct543Source.sourceRow (perm r) j:=by
 have hd:=desc_old ⟨r,hr⟩ h
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct543Data.rowDescriptor[perm r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct543Source.sourceRow
 rw [hd];rfl
theorem source_row0 (j:Nat)(hj:j<45):rowAt 0 j=sourceRow 0 j:=by
 unfold rowAt
 rw [r0_exact]
 have H:=(D6Direct524OriginalDense.rowAt_source 0 j (by decide) hj)
 unfold D6Direct524Data.rowAt at H
 rw [D6Direct524Data.r0_exact] at H
 exact H
theorem source_row1 (j:Nat)(hj:j<45):rowAt 1 j=sourceRow 1 j:=by
 unfold rowAt
 rw [r1_exact]
 have H:=(D6Direct524OriginalDense.rowAt_source 1 j (by decide) hj)
 unfold D6Direct524Data.rowAt at H
 rw [D6Direct524Data.r1_exact] at H
 exact H
theorem source_row2 (j:Nat)(hj:j<45):rowAt 2 j=sourceRow 2 j:=by
 unfold rowAt
 rw [r2_exact]
 have H:=(D6Direct524OriginalDense.rowAt_source 2 j (by decide) hj)
 unfold D6Direct524Data.rowAt at H
 rw [D6Direct524Data.r2_exact] at H
 exact H
theorem source_row3 (j:Nat)(hj:j<45):rowAt 3 j=sourceRow 3 j:=by
 unfold rowAt
 rw [r3_exact]
 have H:=(D6Direct524OriginalDense.rowAt_source 3 j (by decide) hj)
 unfold D6Direct524Data.rowAt at H
 rw [D6Direct524Data.r3_exact] at H
 exact H
theorem source_row4 (j:Nat)(hj:j<45):rowAt 4 j=sourceRow 4 j:=by
 unfold rowAt
 rw [r4_exact]
 have H:=(D6Direct524OriginalDense.rowAt_source 4 j (by decide) hj)
 unfold D6Direct524Data.rowAt at H
 rw [D6Direct524Data.r4_exact] at H
 exact H
theorem source_row5 (j:Nat)(hj:j<45):rowAt 5 j=sourceRow 5 j:=by
 unfold rowAt
 rw [r5_exact]
 have H:=(D6Direct524OriginalDense.rowAt_source 5 j (by decide) hj)
 unfold D6Direct524Data.rowAt at H
 rw [D6Direct524Data.r5_exact] at H
 exact H
theorem source_row6 (j:Nat)(hj:j<45):rowAt 6 j=sourceRow 6 j:=by
 unfold rowAt
 rw [r6_exact]
 have H:=(D6Direct524OriginalDense.rowAt_source 6 j (by decide) hj)
 unfold D6Direct524Data.rowAt at H
 rw [D6Direct524Data.r6_exact] at H
 exact H
theorem source_row7 (j:Nat)(hj:j<45):rowAt 7 j=sourceRow 7 j:=by
 unfold rowAt
 rw [r7_exact]
 have H:=(D6Direct524OriginalDense.rowAt_source 7 j (by decide) hj)
 unfold D6Direct524Data.rowAt at H
 rw [D6Direct524Data.r7_exact] at H
 exact H
theorem source_row8 (j:Nat)(hj:j<45):rowAt 8 j=sourceRow 8 j:=by
 unfold rowAt
 rw [r8_exact]
 have H:=(D6Direct524OriginalDense.rowAt_source 8 j (by decide) hj)
 unfold D6Direct524Data.rowAt at H
 rw [D6Direct524Data.r8_exact] at H
 exact H
theorem source_row9 (j:Nat)(hj:j<45):rowAt 9 j=sourceRow 9 j:=by
 unfold rowAt
 rw [r9_exact]
 have H:=(D6Direct525OriginalDense.rowAt_source 9 j (by decide) hj)
 unfold D6Direct525Data.rowAt at H
 rw [D6Direct525Data.r9_exact] at H
 exact H
theorem source_row10 (j:Nat)(hj:j<45):rowAt 10 j=sourceRow 10 j:=by
 unfold rowAt
 rw [r10_exact]
 have H:=(D6Direct525OriginalDense.rowAt_source 10 j (by decide) hj)
 unfold D6Direct525Data.rowAt at H
 rw [D6Direct525Data.r10_exact] at H
 exact H
theorem source_row11 (j:Nat)(hj:j<45):rowAt 11 j=sourceRow 11 j:=by
 unfold rowAt
 rw [r11_exact]
 have H:=congrArg (D6Direct522Data.lookup j) (D6Direct528SourceAll.actual_source_sparse 11 (by decide))
 rw [D6Direct528Data.r11_exact] at H
 unfold D6Direct528SourceAll.sparseRow D6Direct528SourceAll.denseRow at H
 rw [D6DirectOriginalDenseCore.lookup_filtered_map _ _ _ List.nodup_range,if_pos (List.mem_range.mpr hj)] at H
 exact H.symm
theorem source_row12 (j:Nat)(hj:j<45):rowAt 12 j=sourceRow 12 j:=by
 unfold rowAt
 rw [r12_exact]
 have H:=congrArg (D6Direct522Data.lookup j) (D6Direct528SourceAll.actual_source_sparse 12 (by decide))
 rw [D6Direct528Data.r12_exact] at H
 unfold D6Direct528SourceAll.sparseRow D6Direct528SourceAll.denseRow at H
 rw [D6DirectOriginalDenseCore.lookup_filtered_map _ _ _ List.nodup_range,if_pos (List.mem_range.mpr hj)] at H
 exact H.symm
theorem source_row13 (j:Nat)(hj:j<45):rowAt 13 j=sourceRow 13 j:=by
 unfold rowAt
 rw [r13_exact]
 have H:=(D6Direct524OriginalDense.rowAt_source 15 j (by decide) hj)
 unfold D6Direct524Data.rowAt at H
 rw [D6Direct524Data.r15_exact] at H
 exact H
theorem source_row14 (j:Nat)(hj:j<45):rowAt 14 j=sourceRow 14 j:=by
 unfold rowAt
 rw [r14_exact]
 have H:=(D6Direct524OriginalDense.rowAt_source 16 j (by decide) hj)
 unfold D6Direct524Data.rowAt at H
 rw [D6Direct524Data.r16_exact] at H
 exact H
theorem source_row15 (j:Nat)(hj:j<45):rowAt 15 j=sourceRow 15 j:=by
 unfold rowAt
 rw [r15_exact]
 have H:=(D6Direct524OriginalDense.rowAt_source 17 j (by decide) hj)
 unfold D6Direct524Data.rowAt at H
 rw [D6Direct524Data.r17_exact] at H
 exact H
theorem source_row16 (j:Nat)(hj:j<45):rowAt 16 j=sourceRow 16 j:=by
 unfold rowAt
 rw [r16_exact]
 have H:=(D6Direct524OriginalDense.rowAt_source 18 j (by decide) hj)
 unfold D6Direct524Data.rowAt at H
 rw [D6Direct524Data.r18_exact] at H
 exact H
theorem source_row17 (j:Nat)(hj:j<45):rowAt 17 j=sourceRow 17 j:=by
 unfold rowAt
 rw [r17_exact]
 have H:=(D6Direct542SourceAll.rowAt_source 15 j (by decide) hj)
 unfold D6Direct542Data.rowAt at H
 rw [D6Direct542Data.r15_exact] at H
 exact H
theorem source_row18 (j:Nat)(hj:j<45):rowAt 18 j=sourceRow 18 j:=by
 unfold rowAt
 rw [r18_exact]
 have H:=(D6Direct542SourceAll.rowAt_source 16 j (by decide) hj)
 unfold D6Direct542Data.rowAt at H
 rw [D6Direct542Data.r16_exact] at H
 exact H
theorem source_row19 (j:Nat)(hj:j<45):rowAt 19 j=sourceRow 19 j:=by
 unfold rowAt
 rw [r19_exact]
 have H:=(D6Direct542SourceAll.rowAt_source 17 j (by decide) hj)
 unfold D6Direct542Data.rowAt at H
 rw [D6Direct542Data.r17_exact] at H
 exact H
theorem source_row20 (j:Nat)(hj:j<45):rowAt 20 j=sourceRow 20 j:=by
 unfold rowAt
 rw [r20_exact]
 have H:=(D6Direct542SourceAll.rowAt_source 18 j (by decide) hj)
 unfold D6Direct542Data.rowAt at H
 rw [D6Direct542Data.r18_exact] at H
 exact H
theorem rowAt_source (r j:Nat)(hr:r<21)(hj:j<45):rowAt r j=sourceRow r j:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H];exact source_row0 j hj
 · rw [H];exact source_row1 j hj
 · rw [H];exact source_row2 j hj
 · rw [H];exact source_row3 j hj
 · rw [H];exact source_row4 j hj
 · rw [H];exact source_row5 j hj
 · rw [H];exact source_row6 j hj
 · rw [H];exact source_row7 j hj
 · rw [H];exact source_row8 j hj
 · rw [H];exact source_row9 j hj
 · rw [H];exact source_row10 j hj
 · rw [H];exact source_row11 j hj
 · rw [H];exact source_row12 j hj
 · rw [H];exact source_row13 j hj
 · rw [H];exact source_row14 j hj
 · rw [H];exact source_row15 j hj
 · rw [H];exact source_row16 j hj
 · rw [H];exact source_row17 j hj
 · rw [H];exact source_row18 j hj
 · rw [H];exact source_row19 j hj
 · rw [H];exact source_row20 j hj
#print axioms perm_range
#print axioms perm_inj
#print axioms desc_old
#print axioms sourceRow_old
#print axioms rowAt_source
end D6Direct546Source

