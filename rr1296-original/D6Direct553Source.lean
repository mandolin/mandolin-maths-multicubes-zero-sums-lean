import D6Direct550SourceAll
import D6Direct530OriginalDense
import D6RankListPermutationCore
import D6Direct529OriginalDense
import D6DirectOriginalDenseCore
import D6Direct553Data
namespace D6Direct553Source
open D6Direct553Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label553 : RRLabel := labelLinear (553:Fin 1296)
theorem label553_flags : (List.finRange 4).map (fun j => (label553.1 j).val)=flags := by decide +kernel
theorem label553_trits : (List.finRange 4).map (fun j => (label553.2 j).val)=trits := by decide +kernel
theorem label553_back : (RR1296OriginalLabelInverse.code label553).val=553 := by decide +kernel
theorem label553_n : rrN label553=17 := by decide +kernel
theorem label553_rowCount : nfixSource label553=24 := by decide +kernel
theorem label553_colCount : rrColumnCount (rrN label553)=48 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label553 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label553) := by decide +kernel
theorem denom_source (r:Fin 24) :
  rowDen[r.val]?.getD 0=RR1296RawMotherExtract.denominator
    (rowDescriptor[r.val]?.getD (0,0)).1 (rowDescriptor[r.val]?.getD (0,0)).2 := by
  revert r; decide +kernel
theorem denom_nonzero (r:Fin 24) : rowDen[r.val]?.getD 0≠0 := by
  revert r; decide +kernel
def fastColumn (g j:Nat) : Nat :=
  let m := mon[j]?.getD (0,0)
  let shift := if g=1 then 6 else 0
  m.1+shift+(if m.2=0 then 0 else if m.2=1 then 24 else 46)
theorem fast_col1 (j:Fin 48) : fastColumn 1 j.val=masterIndex 553 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 48) : fastColumn 0 j.val=masterIndex 553 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 48) : fastColumn g j.val=masterIndex 553 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 553 g j.val=masterIndex 553 0 j.val := by
      unfold masterIndex adjustedMonomial
      simp [h]
    exact A.trans ((fast_col0 j).trans B.symm)
def sourceRow (r j:Nat) : Six Int :=
  let d := rowDescriptor[r]?.getD (0,0)
  let c := fastColumn d.1 j
  let f := RR1296RawMotherExtract.numerator d.1 d.2 c
  ⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩
theorem weight_source (j:Fin 48) :
    weightAt j.val=(2:Int)^(mon[j.val]?.getD (0,0)).1*32^(mon[j.val]?.getD (0,0)).2 := by
  revert j;decide +kernel
#print axioms label553_flags
#print axioms label553_trits
#print axioms label553_back
#print axioms label553_n
#print axioms label553_rowCount
#print axioms label553_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
open D6RankListPermutationCore
def perm (r:Nat):Nat:=if r<10 then r else if r=10 then 22 else if r=11 then 23 else if r<24 then r-2 else r
theorem perm_lt (r:Nat)(hr:r<24):perm r<24:=by unfold perm;split <;> (try split) <;> (try split) <;> (try split) <;> omega
theorem perm_inj (r c:Nat)(H:perm r=perm c):r=c:=by unfold perm at H;split at H <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> omega
theorem perm_range:((List.range 24).map perm).Perm (List.range 24):=by decide +kernel
theorem desc_old (r:Fin 24):r.val≠10∧r.val≠11→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct550Data.rowDescriptor[perm r.val]?.getD (0,0)):=by revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<24)(h:r≠10∧r≠11):sourceRow r j=D6Direct550Source.sourceRow (perm r) j:=by
 have hd:=desc_old ⟨r,hr⟩ h
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct550Data.rowDescriptor[perm r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct550Source.sourceRow
 rw [hd];rfl
theorem source_row0 (j:Nat)(hj:j<48):rowAt 0 j=sourceRow 0 j:=by
 unfold rowAt
 rw [r0_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 0 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r0_exact] at H
 exact H
theorem source_row1 (j:Nat)(hj:j<48):rowAt 1 j=sourceRow 1 j:=by
 unfold rowAt
 rw [r1_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 1 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r1_exact] at H
 exact H
theorem source_row2 (j:Nat)(hj:j<48):rowAt 2 j=sourceRow 2 j:=by
 unfold rowAt
 rw [r2_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 2 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r2_exact] at H
 exact H
theorem source_row3 (j:Nat)(hj:j<48):rowAt 3 j=sourceRow 3 j:=by
 unfold rowAt
 rw [r3_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 3 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r3_exact] at H
 exact H
theorem source_row4 (j:Nat)(hj:j<48):rowAt 4 j=sourceRow 4 j:=by
 unfold rowAt
 rw [r4_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 4 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r4_exact] at H
 exact H
theorem source_row5 (j:Nat)(hj:j<48):rowAt 5 j=sourceRow 5 j:=by
 unfold rowAt
 rw [r5_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 5 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r5_exact] at H
 exact H
theorem source_row6 (j:Nat)(hj:j<48):rowAt 6 j=sourceRow 6 j:=by
 unfold rowAt
 rw [r6_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 6 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r6_exact] at H
 exact H
theorem source_row7 (j:Nat)(hj:j<48):rowAt 7 j=sourceRow 7 j:=by
 unfold rowAt
 rw [r7_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 7 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r7_exact] at H
 exact H
theorem source_row8 (j:Nat)(hj:j<48):rowAt 8 j=sourceRow 8 j:=by
 unfold rowAt
 rw [r8_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 8 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r8_exact] at H
 exact H
theorem source_row9 (j:Nat)(hj:j<48):rowAt 9 j=sourceRow 9 j:=by
 unfold rowAt
 rw [r9_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 9 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r9_exact] at H
 exact H
theorem source_row10 (j:Nat)(hj:j<48):rowAt 10 j=sourceRow 10 j:=by
 unfold rowAt
 rw [r10_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 10 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r10_exact] at H
 exact H
theorem source_row11 (j:Nat)(hj:j<48):rowAt 11 j=sourceRow 11 j:=by
 unfold rowAt
 rw [r11_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 11 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r11_exact] at H
 exact H
theorem source_row12 (j:Nat)(hj:j<48):rowAt 12 j=sourceRow 12 j:=by
 unfold rowAt
 rw [r12_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 14 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r14_exact] at H
 exact H
theorem source_row13 (j:Nat)(hj:j<48):rowAt 13 j=sourceRow 13 j:=by
 unfold rowAt
 rw [r13_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 15 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r15_exact] at H
 exact H
theorem source_row14 (j:Nat)(hj:j<48):rowAt 14 j=sourceRow 14 j:=by
 unfold rowAt
 rw [r14_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 16 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r16_exact] at H
 exact H
theorem source_row15 (j:Nat)(hj:j<48):rowAt 15 j=sourceRow 15 j:=by
 unfold rowAt
 rw [r15_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 17 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r17_exact] at H
 exact H
theorem source_row16 (j:Nat)(hj:j<48):rowAt 16 j=sourceRow 16 j:=by
 unfold rowAt
 rw [r16_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 18 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r18_exact] at H
 exact H
theorem source_row17 (j:Nat)(hj:j<48):rowAt 17 j=sourceRow 17 j:=by
 unfold rowAt
 rw [r17_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 19 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r19_exact] at H
 exact H
theorem source_row18 (j:Nat)(hj:j<48):rowAt 18 j=sourceRow 18 j:=by
 unfold rowAt
 rw [r18_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 20 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r20_exact] at H
 exact H
theorem source_row19 (j:Nat)(hj:j<48):rowAt 19 j=sourceRow 19 j:=by
 unfold rowAt
 rw [r19_exact]
 have H:=(D6Direct529OriginalDense.rowAt_source 21 j (by decide) hj)
 unfold D6Direct529Data.rowAt at H
 rw [D6Direct529Data.r21_exact] at H
 exact H
theorem source_row20 (j:Nat)(hj:j<48):rowAt 20 j=sourceRow 20 j:=by
 unfold rowAt
 rw [r20_exact]
 have H:=(D6Direct550SourceAll.rowAt_source 18 j (by decide) hj)
 unfold D6Direct550Data.rowAt at H
 rw [D6Direct550Data.r18_exact] at H
 exact H
theorem source_row21 (j:Nat)(hj:j<48):rowAt 21 j=sourceRow 21 j:=by
 unfold rowAt
 rw [r21_exact]
 have H:=(D6Direct550SourceAll.rowAt_source 19 j (by decide) hj)
 unfold D6Direct550Data.rowAt at H
 rw [D6Direct550Data.r19_exact] at H
 exact H
theorem source_row22 (j:Nat)(hj:j<48):rowAt 22 j=sourceRow 22 j:=by
 unfold rowAt
 rw [r22_exact]
 have H:=(D6Direct550SourceAll.rowAt_source 20 j (by decide) hj)
 unfold D6Direct550Data.rowAt at H
 rw [D6Direct550Data.r20_exact] at H
 exact H
theorem source_row23 (j:Nat)(hj:j<48):rowAt 23 j=sourceRow 23 j:=by
 unfold rowAt
 rw [r23_exact]
 have H:=(D6Direct550SourceAll.rowAt_source 21 j (by decide) hj)
 unfold D6Direct550Data.rowAt at H
 rw [D6Direct550Data.r21_exact] at H
 exact H
theorem rowAt_source (r j:Nat)(hr:r<24)(hj:j<48):rowAt r j=sourceRow r j:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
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
 · rw [H];exact source_row21 j hj
 · rw [H];exact source_row22 j hj
 · rw [H];exact source_row23 j hj
#print axioms perm_range
#print axioms perm_inj
#print axioms desc_old
#print axioms sourceRow_old
#print axioms rowAt_source
end D6Direct553Source
