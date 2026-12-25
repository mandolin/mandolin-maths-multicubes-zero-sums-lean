import D6Direct531SourceAll
import D6Direct531OriginalDense
import D6DirectOriginalDenseCore
import D6Direct549Data
namespace D6Direct549Source
open D6Direct549Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label549 : RRLabel := labelLinear (549:Fin 1296)
theorem label549_flags : (List.finRange 4).map (fun j => (label549.1 j).val)=flags := by decide +kernel
theorem label549_trits : (List.finRange 4).map (fun j => (label549.2 j).val)=trits := by decide +kernel
theorem label549_back : (RR1296OriginalLabelInverse.code label549).val=549 := by decide +kernel
theorem label549_n : rrN label549=16 := by decide +kernel
theorem label549_rowCount : nfixSource label549=21 := by decide +kernel
theorem label549_colCount : rrColumnCount (rrN label549)=45 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label549 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label549) := by decide +kernel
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
theorem fast_col1 (j:Fin 45) : fastColumn 1 j.val=masterIndex 549 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 45) : fastColumn 0 j.val=masterIndex 549 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 45) : fastColumn g j.val=masterIndex 549 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 549 g j.val=masterIndex 549 0 j.val := by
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
#print axioms label549_flags
#print axioms label549_trits
#print axioms label549_back
#print axioms label549_n
#print axioms label549_rowCount
#print axioms label549_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
open D6DirectOriginalDenseCore
def perm (r:Nat):Nat:=if r<13 then r else if r<17 then r+4 else if r<21 then r-4 else r
theorem perm_lt (r:Nat)(hr:r<21):perm r<21:=by unfold perm;split <;> (try split) <;> (try split) <;> omega
theorem perm_invol (r:Nat):perm (perm r)=r:=by unfold perm;split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
theorem perm_eq (r c:Nat):(perm r=perm c)↔r=c:=by
 constructor
 · intro h;have H:=congrArg perm h;rw [perm_invol,perm_invol] at H;exact H
 · intro h;rw [h]
theorem perm_range:((List.range 21).map perm).Perm (List.range 21):=by decide +kernel
theorem desc_old (r:Fin 21):r.val<17→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct531Data.rowDescriptor[perm r.val]?.getD (0,0)):=by revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<21)(h:r<17):sourceRow r j=D6Direct531Source.sourceRow (perm r) j:=by
 have hd:=desc_old ⟨r,hr⟩ h
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct531Data.rowDescriptor[perm r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct531Source.sourceRow
 rw [hd];rfl
theorem rows_old (r:Nat)(hr:r<21)(h:r<17):(rows[r]?.getD [])=(D6Direct531Data.rows[perm r]?.getD []):=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16:=by omega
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
theorem source_old (r j:Nat)(hr:r<21)(hj:j<45)(h:r<17):rowAt r j=sourceRow r j:=by
 unfold rowAt
 rw [rows_old r hr h]
 have H:=D6Direct531OriginalDense.rowAt_source (perm r) j (perm_lt r hr) hj
 unfold D6Direct531Data.rowAt at H
 rw [H,sourceRow_old r j hr h]

#print axioms perm_range
#print axioms perm_invol
#print axioms desc_old
#print axioms sourceRow_old
#print axioms rows_old
#print axioms source_old
end D6Direct549Source
