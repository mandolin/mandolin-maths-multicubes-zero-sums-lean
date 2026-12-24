import D6Direct540SourceAll
import D6Direct523SourceAll
import D6DirectOriginalDenseCore
import D6Direct541Data
namespace D6Direct541Source
open D6Direct541Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label541 : RRLabel := labelLinear (541:Fin 1296)
theorem label541_flags : (List.finRange 4).map (fun j => (label541.1 j).val)=flags := by decide +kernel
theorem label541_trits : (List.finRange 4).map (fun j => (label541.2 j).val)=trits := by decide +kernel
theorem label541_back : (RR1296OriginalLabelInverse.code label541).val=541 := by decide +kernel
theorem label541_n : rrN label541=15 := by decide +kernel
theorem label541_rowCount : nfixSource label541=18 := by decide +kernel
theorem label541_colCount : rrColumnCount (rrN label541)=42 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label541 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label541) := by decide +kernel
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
theorem fast_col1 (j:Fin 42) : fastColumn 1 j.val=masterIndex 541 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 42) : fastColumn 0 j.val=masterIndex 541 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 42) : fastColumn g j.val=masterIndex 541 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 541 g j.val=masterIndex 541 0 j.val := by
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
#print axioms label541_flags
#print axioms label541_trits
#print axioms label541_back
#print axioms label541_n
#print axioms label541_rowCount
#print axioms label541_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
open D6DirectOriginalDenseCore
def perm (r:Nat):Nat:=if r<10 then r else if r<14 then r+4 else if r<18 then r-4 else r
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
def old540Index (r:Nat):Nat:=if r<9 then r else r-1
theorem desc_old540 (r:Fin 18):r.val≠9→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct540Data.rowDescriptor[old540Index r.val]?.getD (0,0)):=by revert r;decide +kernel
theorem sourceRow_old540 (r j:Nat)(hr:r<18)(h:r≠9):sourceRow r j=D6Direct540Source.sourceRow (old540Index r) j:=by
 have hd:=desc_old540 ⟨r,hr⟩ h
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct540Data.rowDescriptor[old540Index r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct540Source.sourceRow
 rw [hd];rfl
theorem rows_old540 (r:Nat)(hr:r<18)(h:r≠9):(rows[r]?.getD [])=(D6Direct540Data.rows[old540Index r]?.getD []):=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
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
theorem rows_old523 (r:Nat)(hr:r<14):(rows[r]?.getD [])=D6Direct523.row (perm r):=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13:=by omega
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
theorem rowAt_source (r j:Nat)(hr:r<18)(hj:j<42):rowAt r j=sourceRow r j:=by
 by_cases h:r=9
 · subst r
   change D6Direct522Data.lookup j (D6Direct523.row 9)=D6Direct523Source.sourceRow 9 j
   rw [←D6Direct523SourceAll.source_sparse9]
   unfold D6Direct523SourceAll.sparseRow D6Direct523SourceAll.denseRow
   rw [lookup_filtered_map _ _ _ List.nodup_range,if_pos (List.mem_range.mpr hj)]
 · unfold rowAt
   rw [rows_old540 r hr h,sourceRow_old540 r j hr h]
   exact D6Direct540SourceAll.rowAt_source (old540Index r) j (by unfold old540Index;split <;> omega) hj
#print axioms perm_range
#print axioms perm_invol
#print axioms desc_old540
#print axioms sourceRow_old540
#print axioms rows_old540
#print axioms rows_old523
#print axioms rowAt_source
end D6Direct541Source
