import RR1296Direct522SourceAll
import D6Direct538Source
import D6Direct536SourceAll
import D6Direct539Data
namespace D6Direct539Source
open D6Direct539Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label539 : RRLabel := labelLinear (539:Fin 1296)
theorem label539_flags : (List.finRange 4).map (fun j => (label539.1 j).val)=flags := by decide +kernel
theorem label539_trits : (List.finRange 4).map (fun j => (label539.2 j).val)=trits := by decide +kernel
theorem label539_back : (RR1296OriginalLabelInverse.code label539).val=539 := by decide +kernel
theorem label539_n : rrN label539=18 := by decide +kernel
theorem label539_rowCount : nfixSource label539=27 := by decide +kernel
theorem label539_colCount : rrColumnCount (rrN label539)=51 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label539 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label539) := by decide +kernel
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
theorem fast_col1 (j:Fin 51) : fastColumn 1 j.val=masterIndex 539 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 51) : fastColumn 0 j.val=masterIndex 539 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 51) : fastColumn g j.val=masterIndex 539 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 539 g j.val=masterIndex 539 0 j.val := by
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
#print axioms label539_flags
#print axioms label539_trits
#print axioms label539_back
#print axioms label539_n
#print axioms label539_rowCount
#print axioms label539_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
def oldIndex (r:Nat):Nat:=if r<10 then r else r-1
theorem desc_old (r:Fin 27):r.val≠10→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct538Data.rowDescriptor[oldIndex r.val]?.getD (0,0)):=by
 revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<27)(h:r≠10):sourceRow r j=D6Direct538Source.sourceRow (oldIndex r) j:=by
 have hd:=desc_old ⟨r,hr⟩ h
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct538Data.rowDescriptor[oldIndex r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct538Source.sourceRow
 rw [hd]
 rfl
theorem sourceRow_inserted (j:Nat):sourceRow 10 j=D6Direct536Source.sourceRow 10 j:=by rfl
theorem old_rows_same (r:Nat)(hr:r<27)(h:r≠10):(rows[r]?.getD [])=(D6Direct538Data.rows[oldIndex r]?.getD []):=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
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
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
theorem rowAt_source (r j:Nat)(hr:r<27)(hj:j<51):rowAt r j=sourceRow r j:=by
 by_cases h:r=10
 · subst r
   rw [sourceRow_inserted j,←D6Direct536SourceAll.rowAt_source 10 j (by decide) hj]
   rfl
 · have E:=old_rows_same r hr h
   unfold rowAt
   rw [E]
   change D6Direct538Data.rowAt (oldIndex r) j=_
   have ht:oldIndex r<27:=by unfold oldIndex;split <;> omega
   rw [D6Direct538Source.rowAt_source _ j ht hj]
   exact (sourceRow_old r j hr h).symm
#print axioms desc_old
#print axioms sourceRow_old
#print axioms sourceRow_inserted
#print axioms old_rows_same
#print axioms rowAt_source
end D6Direct539Source
