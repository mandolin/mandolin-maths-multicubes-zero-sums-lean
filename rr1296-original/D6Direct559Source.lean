import D6Direct554SourceAll
import D6Direct537SourceAll
import D6Direct536OriginalDense
import D6Direct536OriginalDense
import D6DirectOriginalDenseCore
import RR1296Direct522SourceAll
import D6Direct559Data
import D6SourceWidenExisting
import D6Direct535OriginalDense
import D6Direct533OriginalDense
import D6Direct534OriginalDense
import D6Direct532OriginalDense
import D6Direct529SourceReuseCore
namespace D6Direct559Source
open D6Direct559Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label559 : RRLabel := labelLinear (559:Fin 1296)
theorem label559_flags : (List.finRange 4).map (fun j => (label559.1 j).val)=flags := by decide +kernel
theorem label559_trits : (List.finRange 4).map (fun j => (label559.2 j).val)=trits := by decide +kernel
theorem label559_back : (RR1296OriginalLabelInverse.code label559).val=559 := by decide +kernel
theorem label559_n : rrN label559=18 := by decide +kernel
theorem label559_rowCount : nfixSource label559=27 := by decide +kernel
theorem label559_colCount : rrColumnCount (rrN label559)=51 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label559 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label559) := by decide +kernel
theorem denom_source (r:Fin 27) :
  rowDen[r.val]?.getD 0=RR1296RawMotherExtract.denominator
    (rowDescriptor[r.val]?.getD (0,0)).1 (rowDescriptor[r.val]?.getD (0,0)).2 := by
  revert r; decide +kernel
theorem denom_nonzero (r:Fin 27) : rowDen[r.val]?.getD 0≠0 := by
  revert r; decide +kernel
def fastColumn (g j:Nat) : Nat :=
  let m := mon[j]?.getD (0,0)
  let shift := if g=1 then 5 else 0
  m.1+shift+(if m.2=0 then 0 else if m.2=1 then 24 else 46)
theorem fast_col1 (j:Fin 51) : fastColumn 1 j.val=masterIndex 559 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 51) : fastColumn 0 j.val=masterIndex 559 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 51) : fastColumn g j.val=masterIndex 559 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 559 g j.val=masterIndex 559 0 j.val := by
      unfold masterIndex adjustedMonomial
      simp [h]
    exact A.trans ((fast_col0 j).trans B.symm)
def sourceRow (r j:Nat) : Six Int :=
  let d := rowDescriptor[r]?.getD (0,0)
  let c := fastColumn d.1 j
  let f := RR1296RawMotherExtract.numerator d.1 d.2 c
  ⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩
theorem weight_source (j:Fin 51) :
    weightAt j.val=(2:Int)^(mon[j.val]?.getD (0,0)).1*32^(mon[j.val]?.getD (0,0)).2 := by
  revert j;decide +kernel
#print axioms label559_flags
#print axioms label559_trits
#print axioms label559_back
#print axioms label559_n
#print axioms label559_rowCount
#print axioms label559_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
def perm (r:Nat):Nat:=if r<10 then r else if r<22 then r+3 else if r<26 then (if r=25 then 26 else r-12) else if r=26 then 25 else r
theorem perm_lt (r:Nat)(hr:r<27):perm r<27:=by unfold perm;split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
theorem perm_inj (r c:Nat)(H:perm r=perm c):r=c:=by unfold perm at H;split at H <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> omega
theorem perm_eq (r c:Nat):(perm r=perm c)↔r=c:=by
 constructor
 · exact perm_inj r c
 · intro h;rw [h]
theorem perm_range:((List.range 27).map perm).Perm (List.range 27):=by decide +kernel
theorem desc_old (r:Fin 27):r.val<22∨26≤r.val→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct536Data.rowDescriptor[perm r.val]?.getD (0,0)):=by revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<27)(h:r<22∨26≤r):sourceRow r j=D6Direct536Source.sourceRow (perm r) j:=by
 have hd:=desc_old ⟨r,hr⟩ h
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct536Data.rowDescriptor[perm r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct536Source.sourceRow
 rw [hd];rfl
theorem rows_old (r:Nat)(hr:r<27)(h:r<22∨26≤r):(rows[r]?.getD [])=(D6Direct536Data.rows[perm r]?.getD []):=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=26:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
theorem source_row0 (j:Nat)(hj:j<51):rowAt 0 j=sourceRow 0 j:=by
 unfold rowAt
 rw [r0_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 0 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r0_exact] at H
 exact H
theorem source_row1 (j:Nat)(hj:j<51):rowAt 1 j=sourceRow 1 j:=by
 unfold rowAt
 rw [r1_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 1 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r1_exact] at H
 exact H
theorem source_row2 (j:Nat)(hj:j<51):rowAt 2 j=sourceRow 2 j:=by
 unfold rowAt
 rw [r2_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 2 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r2_exact] at H
 exact H
theorem source_row3 (j:Nat)(hj:j<51):rowAt 3 j=sourceRow 3 j:=by
 unfold rowAt
 rw [r3_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 3 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r3_exact] at H
 exact H
theorem source_row4 (j:Nat)(hj:j<51):rowAt 4 j=sourceRow 4 j:=by
 unfold rowAt
 rw [r4_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 4 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r4_exact] at H
 exact H
theorem source_row5 (j:Nat)(hj:j<51):rowAt 5 j=sourceRow 5 j:=by
 unfold rowAt
 rw [r5_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 5 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r5_exact] at H
 exact H
theorem source_row6 (j:Nat)(hj:j<51):rowAt 6 j=sourceRow 6 j:=by
 unfold rowAt
 rw [r6_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 6 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r6_exact] at H
 exact H
theorem source_row7 (j:Nat)(hj:j<51):rowAt 7 j=sourceRow 7 j:=by
 unfold rowAt
 rw [r7_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 7 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r7_exact] at H
 exact H
theorem source_row8 (j:Nat)(hj:j<51):rowAt 8 j=sourceRow 8 j:=by
 unfold rowAt
 rw [r8_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 8 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r8_exact] at H
 exact H
theorem source_row9 (j:Nat)(hj:j<51):rowAt 9 j=sourceRow 9 j:=by
 unfold rowAt
 rw [r9_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 9 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r9_exact] at H
 exact H
theorem source_row10 (j:Nat)(hj:j<51):rowAt 10 j=sourceRow 10 j:=by
 unfold rowAt
 rw [r10_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 13 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r13_exact] at H
 exact H
theorem source_row11 (j:Nat)(hj:j<51):rowAt 11 j=sourceRow 11 j:=by
 unfold rowAt
 rw [r11_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 14 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r14_exact] at H
 exact H
theorem source_row12 (j:Nat)(hj:j<51):rowAt 12 j=sourceRow 12 j:=by
 unfold rowAt
 rw [r12_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 15 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r15_exact] at H
 exact H
theorem source_row13 (j:Nat)(hj:j<51):rowAt 13 j=sourceRow 13 j:=by
 unfold rowAt
 rw [r13_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 16 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r16_exact] at H
 exact H
theorem source_row14 (j:Nat)(hj:j<51):rowAt 14 j=sourceRow 14 j:=by
 unfold rowAt
 rw [r14_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 17 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r17_exact] at H
 exact H
theorem source_row15 (j:Nat)(hj:j<51):rowAt 15 j=sourceRow 15 j:=by
 unfold rowAt
 rw [r15_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 18 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r18_exact] at H
 exact H
theorem source_row16 (j:Nat)(hj:j<51):rowAt 16 j=sourceRow 16 j:=by
 unfold rowAt
 rw [r16_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 19 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r19_exact] at H
 exact H
theorem source_row17 (j:Nat)(hj:j<51):rowAt 17 j=sourceRow 17 j:=by
 unfold rowAt
 rw [r17_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 20 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r20_exact] at H
 exact H
theorem source_row18 (j:Nat)(hj:j<51):rowAt 18 j=sourceRow 18 j:=by
 unfold rowAt
 rw [r18_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 21 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r21_exact] at H
 exact H
theorem source_row19 (j:Nat)(hj:j<51):rowAt 19 j=sourceRow 19 j:=by
 unfold rowAt
 rw [r19_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 22 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r22_exact] at H
 exact H
theorem source_row20 (j:Nat)(hj:j<51):rowAt 20 j=sourceRow 20 j:=by
 unfold rowAt
 rw [r20_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 23 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r23_exact] at H
 exact H
theorem source_row21 (j:Nat)(hj:j<51):rowAt 21 j=sourceRow 21 j:=by
 unfold rowAt
 rw [r21_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 24 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r24_exact] at H
 exact H
theorem source_row22 (j:Nat)(hj:j<51):rowAt 22 j=sourceRow 22 j:=by
 unfold rowAt
 rw [r22_exact]
 have H:=(D6Direct554SourceAll.rowAt_source 21 j (by decide) hj)
 unfold D6Direct554Data.rowAt at H
 rw [D6Direct554Data.r21_exact] at H
 exact H
theorem source_row23 (j:Nat)(hj:j<51):rowAt 23 j=sourceRow 23 j:=by
 unfold rowAt
 rw [r23_exact]
 have H:=(D6Direct554SourceAll.rowAt_source 22 j (by decide) hj)
 unfold D6Direct554Data.rowAt at H
 rw [D6Direct554Data.r22_exact] at H
 exact H
theorem source_row24 (j:Nat)(hj:j<51):rowAt 24 j=sourceRow 24 j:=by
 unfold rowAt
 rw [r24_exact]
 have H:=(D6Direct554SourceAll.rowAt_source 23 j (by decide) hj)
 unfold D6Direct554Data.rowAt at H
 rw [D6Direct554Data.r23_exact] at H
 exact H
theorem source_row25 (j:Nat)(hj:j<51):rowAt 25 j=sourceRow 25 j:=by
 unfold rowAt
 rw [r25_exact]
 have H:=(D6Direct554SourceAll.rowAt_source 24 j (by decide) hj)
 unfold D6Direct554Data.rowAt at H
 rw [D6Direct554Data.r24_exact] at H
 exact H
theorem source_row26 (j:Nat)(hj:j<51):rowAt 26 j=sourceRow 26 j:=by
 unfold rowAt
 rw [r26_exact]
 have H:=(D6Direct536OriginalDense.rowAt_source 25 j (by decide) hj)
 unfold D6Direct536Data.rowAt at H
 rw [D6Direct536Data.r25_exact] at H
 exact H
theorem rowAt_source (r j:Nat)(hr:r<27)(hj:j<51):rowAt r j=sourceRow r j:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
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
 · rw [H];exact source_row24 j hj
 · rw [H];exact source_row25 j hj
 · rw [H];exact source_row26 j hj
#print axioms perm_range
#print axioms perm_inj
#print axioms desc_old
#print axioms sourceRow_old
#print axioms rowAt_source
end D6Direct559Source
