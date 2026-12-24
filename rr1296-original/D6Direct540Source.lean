import RR1296Direct522SourceAll
import D6DirectOriginalDenseCore
import D6Direct540Data
namespace D6Direct540Source
open D6Direct540Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label540 : RRLabel := labelLinear (540:Fin 1296)
theorem label540_flags : (List.finRange 4).map (fun j => (label540.1 j).val)=flags := by decide +kernel
theorem label540_trits : (List.finRange 4).map (fun j => (label540.2 j).val)=trits := by decide +kernel
theorem label540_back : (RR1296OriginalLabelInverse.code label540).val=540 := by decide +kernel
theorem label540_n : rrN label540=15 := by decide +kernel
theorem label540_rowCount : nfixSource label540=18 := by decide +kernel
theorem label540_colCount : rrColumnCount (rrN label540)=42 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label540 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label540) := by decide +kernel
theorem denom_source (r:Fin 18) :
  rowDen[r.val]?.getD 0=RR1296RawMotherExtract.denominator
    (rowDescriptor[r.val]?.getD (0,0)).1 (rowDescriptor[r.val]?.getD (0,0)).2 := by
  revert r; decide +kernel
theorem denom_nonzero (r:Fin 18) : rowDen[r.val]?.getD 0≠0 := by
  revert r; decide +kernel
def fastColumn (g j:Nat) : Nat :=
  let m := mon[j]?.getD (0,0)
  let shift := if g=1 then 8 else 0
  m.1+shift+(if m.2=0 then 0 else if m.2=1 then 24 else 46)
theorem fast_col1 (j:Fin 42) : fastColumn 1 j.val=masterIndex 540 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 42) : fastColumn 0 j.val=masterIndex 540 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 42) : fastColumn g j.val=masterIndex 540 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 540 g j.val=masterIndex 540 0 j.val := by
      unfold masterIndex adjustedMonomial
      simp [h]
    exact A.trans ((fast_col0 j).trans B.symm)
def sourceRow (r j:Nat) : Six Int :=
  let d := rowDescriptor[r]?.getD (0,0)
  let c := fastColumn d.1 j
  let f := RR1296RawMotherExtract.numerator d.1 d.2 c
  ⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩
theorem weight_source (j:Fin 42) :
    weightAt j.val=(2:Int)^(mon[j.val]?.getD (0,0)).1*32^(mon[j.val]?.getD (0,0)).2 := by
  revert j;decide +kernel
#print axioms label540_flags
#print axioms label540_trits
#print axioms label540_back
#print axioms label540_n
#print axioms label540_rowCount
#print axioms label540_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
open D6DirectOriginalDenseCore
def perm (r:Nat):Nat:=if r<9 then r else if r<13 then r+4 else if r<17 then r-4 else r
theorem perm_lt (r:Nat)(hr:r<18):perm r<18:=by unfold perm;split <;> (try split) <;> (try split) <;> omega
theorem perm_invol (r:Nat):perm (perm r)=r:=by
 unfold perm
 split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
theorem perm_eq (r c:Nat):(perm r=perm c)↔r=c:=by
 constructor
 · intro h
   have H:=congrArg perm h
   rw [perm_invol,perm_invol] at H;exact H
 · intro h;rw [h]
theorem perm_range:((List.range 18).map perm).Perm (List.range 18):=by decide +kernel
theorem desc_old (r:Fin 18):r.val<13∨r.val=17→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct522Data.rowDescriptor[perm r.val]?.getD (0,0)):=by
 revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<18)(h:r<13∨r=17):sourceRow r j=RR1296Direct522SourceShape.sourceRow (perm r) j:=by
 have hd:=desc_old ⟨r,hr⟩ h
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct522Data.rowDescriptor[perm r]?.getD (0,0)) at hd
 unfold sourceRow RR1296Direct522SourceShape.sourceRow
 rw [hd];rfl
theorem old_rows_same (r:Nat)(hr:r<18)(h:r<13∨r=17):(rows[r]?.getD [])=(D6Direct522Data.rows[perm r]?.getD []):=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=17:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H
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
theorem old522_lookup_source (r j:Nat)(hr:r<18)(hj:j<42):
 D6Direct522Data.lookup j (D6Direct522Data.rows[r]?.getD [])=RR1296Direct522SourceShape.sourceRow r j:=by
 rw [←RR1296Direct522SourceAll.actual_source_sparse r hr]
 unfold RR1296Direct522SparseBridge.sparseRow RR1296Direct522SparseBridge.denseRow
 rw [lookup_filtered_map _ _ _ List.nodup_range,if_pos (List.mem_range.mpr hj)]
def sparseRow (r:Nat):List (Nat×Six Int):=(List.range 42|>.map (fun j=>(j,sourceRow r j))).filter (fun z=>!decide (z.2=(zero6:Six Int)))
theorem source_old (r j:Nat)(hr:r<18)(hj:j<42)(h:r<13∨r=17):rowAt r j=sourceRow r j:=by
 unfold rowAt
 rw [old_rows_same r hr h,old522_lookup_source _ _ (perm_lt r hr) hj,sourceRow_old r j hr h]
theorem source_new (r j:Nat)(hj:j<42)(h:sparseRow r=rows[r]?.getD []):rowAt r j=sourceRow r j:=by
 unfold rowAt
 rw [←h]
 unfold sparseRow
 rw [lookup_filtered_map _ _ _ List.nodup_range,if_pos (List.mem_range.mpr hj)]
#print axioms perm_range
#print axioms perm_invol
#print axioms desc_old
#print axioms sourceRow_old
#print axioms old_rows_same
#print axioms old522_lookup_source
#print axioms source_old
#print axioms source_new
end D6Direct540Source
