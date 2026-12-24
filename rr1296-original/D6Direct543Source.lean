import D6Direct525SourceAll
import D6Direct525OriginalDense
import D6Direct542SourceAll
import D6DirectOriginalDenseCore
import D6Direct543Data
namespace D6Direct543Source
open D6Direct543Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label543 : RRLabel := labelLinear (543:Fin 1296)
theorem label543_flags : (List.finRange 4).map (fun j => (label543.1 j).val)=flags := by decide +kernel
theorem label543_trits : (List.finRange 4).map (fun j => (label543.2 j).val)=trits := by decide +kernel
theorem label543_back : (RR1296OriginalLabelInverse.code label543).val=543 := by decide +kernel
theorem label543_n : rrN label543=16 := by decide +kernel
theorem label543_rowCount : nfixSource label543=21 := by decide +kernel
theorem label543_colCount : rrColumnCount (rrN label543)=45 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label543 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label543) := by decide +kernel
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
theorem fast_col1 (j:Fin 45) : fastColumn 1 j.val=masterIndex 543 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 45) : fastColumn 0 j.val=masterIndex 543 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 45) : fastColumn g j.val=masterIndex 543 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 543 g j.val=masterIndex 543 0 j.val := by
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
#print axioms label543_flags
#print axioms label543_trits
#print axioms label543_back
#print axioms label543_n
#print axioms label543_rowCount
#print axioms label543_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
open D6DirectOriginalDenseCore
def perm (r:Nat):Nat:=if r<11 then r else if r<15 then r+4 else if r<19 then r-4 else r
theorem perm_lt (r:Nat)(hr:r<21):perm r<21:=by unfold perm;split <;> (try split) <;> (try split) <;> omega
theorem perm_invol (r:Nat):perm (perm r)=r:=by unfold perm;split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
theorem perm_eq (r c:Nat):(perm r=perm c)↔r=c:=by
 constructor
 · intro h;have H:=congrArg perm h;rw [perm_invol,perm_invol] at H;exact H
 · intro h;rw [h]
theorem perm_range:((List.range 21).map perm).Perm (List.range 21):=by decide +kernel
theorem desc_old (r:Fin 21):r.val<15∨19≤r.val→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct525Data.rowDescriptor[perm r.val]?.getD (0,0)):=by revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<21)(h:r<15∨19≤r):sourceRow r j=D6Direct525Source.sourceRow (perm r) j:=by
 have hd:=desc_old ⟨r,hr⟩ h
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct525Data.rowDescriptor[perm r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct525Source.sourceRow
 rw [hd];rfl
theorem rows_old (r:Nat)(hr:r<21)(h:r<15∨19≤r):(rows[r]?.getD [])=(D6Direct525Data.rows[perm r]?.getD []):=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=19 ∨ r=20:=by omega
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
theorem old525_lookup_source (r j:Nat)(hr:r<21)(hj:j<45):
 D6Direct522Data.lookup j (D6Direct525Data.rows[r]?.getD [])=D6Direct525Source.sourceRow r j:=by
 exact D6Direct525OriginalDense.rowAt_source r j hr hj
theorem source_old (r j:Nat)(hr:r<21)(hj:j<45)(h:r<15∨19≤r):rowAt r j=sourceRow r j:=by
 unfold rowAt
 rw [rows_old r hr h,old525_lookup_source _ _ (perm_lt r hr) hj,sourceRow_old r j hr h]
theorem desc_new (r:Fin 21):15≤r.val→r.val<19→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct542Data.rowDescriptor[r.val]?.getD (0,0)):=by revert r;decide +kernel
theorem sourceRow_new (r j:Nat)(hr:r<21)(h1:15≤r)(h2:r<19):sourceRow r j=D6Direct542Source.sourceRow r j:=by
 have hd:=desc_new ⟨r,hr⟩ h1 h2
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct542Data.rowDescriptor[r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct542Source.sourceRow
 rw [hd];rfl
theorem rows_new (r:Nat)(h1:15≤r)(h2:r<19):(rows[r]?.getD [])=(D6Direct542Data.rows[r]?.getD []):=by
 have H:r=15∨r=16∨r=17∨r=18:=by omega
 rcases H with H|H|H|H
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
theorem rowAt_source (r j:Nat)(hr:r<21)(hj:j<45):rowAt r j=sourceRow r j:=by
 by_cases h:r<15∨19≤r
 · exact source_old r j hr hj h
 · unfold rowAt
   rw [rows_new r (by omega) (by omega),sourceRow_new r j hr (by omega) (by omega)]
   exact D6Direct542SourceAll.rowAt_source r j hr hj
#print axioms perm_range
#print axioms perm_invol
#print axioms desc_old
#print axioms sourceRow_old
#print axioms rows_old
#print axioms old525_lookup_source
#print axioms source_old
#print axioms desc_new
#print axioms sourceRow_new
#print axioms rows_new
#print axioms rowAt_source
end D6Direct543Source
