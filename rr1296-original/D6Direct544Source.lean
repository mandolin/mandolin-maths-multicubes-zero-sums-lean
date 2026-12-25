import D6Direct543Source
import D6Direct524OriginalDense
import D6RankListPermutationCore
import D6DirectOriginalDenseCore
import D6Direct544Data
namespace D6Direct544Source
open D6Direct544Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label544 : RRLabel := labelLinear (544:Fin 1296)
theorem label544_flags : (List.finRange 4).map (fun j => (label544.1 j).val)=flags := by decide +kernel
theorem label544_trits : (List.finRange 4).map (fun j => (label544.2 j).val)=trits := by decide +kernel
theorem label544_back : (RR1296OriginalLabelInverse.code label544).val=544 := by decide +kernel
theorem label544_n : rrN label544=16 := by decide +kernel
theorem label544_rowCount : nfixSource label544=21 := by decide +kernel
theorem label544_colCount : rrColumnCount (rrN label544)=45 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label544 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label544) := by decide +kernel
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
theorem fast_col1 (j:Fin 45) : fastColumn 1 j.val=masterIndex 544 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 45) : fastColumn 0 j.val=masterIndex 544 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 45) : fastColumn g j.val=masterIndex 544 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 544 g j.val=masterIndex 544 0 j.val := by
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
#print axioms label544_flags
#print axioms label544_trits
#print axioms label544_back
#print axioms label544_n
#print axioms label544_rowCount
#print axioms label544_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
open D6RankListPermutationCore
def perm (r:Nat):Nat:=moveEarlier 9 20 r
theorem perm_lt (r:Nat)(hr:r<21):perm r<21:=move_bound 9 20 r 21 (by decide) (by decide) hr
theorem perm_inj (r c:Nat)(H:perm r=perm c):r=c:=move_injective 9 20 r c (by decide) H
theorem perm_range:((List.range 21).map perm).Perm (List.range 21):=actual544_perm
theorem desc_old (r:Fin 21):r.val≠9→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct543Data.rowDescriptor[perm r.val]?.getD (0,0)):=by revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<21)(h:r≠9):sourceRow r j=D6Direct543Source.sourceRow (perm r) j:=by
 have hd:=desc_old ⟨r,hr⟩ h
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct543Data.rowDescriptor[perm r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct543Source.sourceRow
 rw [hd];rfl
theorem rows_old (r:Nat)(hr:r<21)(h:r≠9):(rows[r]?.getD [])=(D6Direct543Data.rows[perm r]?.getD []):=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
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
theorem source_old (r j:Nat)(hr:r<21)(hj:j<45)(h:r≠9):rowAt r j=sourceRow r j:=by
 unfold rowAt
 rw [rows_old r hr h,sourceRow_old r j hr h]
 exact D6Direct543Source.rowAt_source (perm r) j (perm_lt r hr) hj
theorem source_new (j:Nat)(hj:j<45):rowAt 9 j=sourceRow 9 j:=by
 change D6Direct524Data.rowAt 9 j=D6Direct524Source.sourceRow 9 j
 exact D6Direct524OriginalDense.rowAt_source 9 j (by decide) hj
theorem rowAt_source (r j:Nat)(hr:r<21)(hj:j<45):rowAt r j=sourceRow r j:=by
 by_cases h:r=9
 · subst r;exact source_new j hj
 · exact source_old r j hr hj h
#print axioms perm_range
#print axioms perm_inj
#print axioms desc_old
#print axioms sourceRow_old
#print axioms rows_old
#print axioms source_old
#print axioms source_new
#print axioms rowAt_source
end D6Direct544Source
