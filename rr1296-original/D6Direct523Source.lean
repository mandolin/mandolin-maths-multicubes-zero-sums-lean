import RR1296Direct522SourceAll
import D6Direct523All
namespace D6Direct523Source
open D6Direct523 D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label523 : RRLabel := labelLinear (523:Fin 1296)
theorem label523_flags : (List.finRange 4).map (fun j => (label523.1 j).val)=flags := by decide +kernel
theorem label523_trits : (List.finRange 4).map (fun j => (label523.2 j).val)=trits := by decide +kernel
theorem label523_back : (RR1296OriginalLabelInverse.code label523).val=523 := by decide +kernel
theorem label523_n : rrN label523=15 := by decide +kernel
theorem label523_rowCount : nfixSource label523=18 := by decide +kernel
theorem label523_colCount : rrColumnCount (rrN label523)=42 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label523 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label523) := by decide +kernel
theorem denom_source (r:Fin 18) :
  den r.val=RR1296RawMotherExtract.denominator
    (rowDescriptor[r.val]?.getD (0,0)).1 (rowDescriptor[r.val]?.getD (0,0)).2 := by
  revert r; decide +kernel
theorem denom_nonzero (r:Fin 18) : den r.val≠0 := by
  revert r; decide +kernel
def fastColumn := RR1296Direct522SourceShape.fastColumn
theorem fast_col1 (j:Fin 42) : fastColumn 1 j.val=masterIndex 523 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 42) : fastColumn 0 j.val=masterIndex 523 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 42) : fastColumn g j.val=masterIndex 523 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,RR1296Direct522SourceShape.fastColumn,h]
    have B:masterIndex 523 g j.val=masterIndex 523 0 j.val := by
      unfold masterIndex adjustedMonomial
      simp [h]
    exact A.trans ((fast_col0 j).trans B.symm)
def sourceRow (r j:Nat) : Six Int :=
  let d := rowDescriptor[r]?.getD (0,0)
  let c := fastColumn d.1 j
  let f := RR1296RawMotherExtract.numerator d.1 d.2 c
  ⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩
theorem weight_source (j:Fin 42) :
    weightAt j.val=(2:Int)^(mon[j.val]?.getD (0,0)).1*32^(mon[j.val]?.getD (0,0)).2 :=
 RR1296Direct522SourceShape.weight_source j
theorem desc_old (r:Fin 18):
 r.val≠9 → (rowDescriptor[r.val]?.getD (0,0))=(D6Direct522Data.rowDescriptor[oldIndex r.val]?.getD (0,0)):=by
 revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<18)(h9:r≠9):
 sourceRow r j=RR1296Direct522SourceShape.sourceRow (oldIndex r) j:=by
 have hd := desc_old ⟨r,hr⟩ h9
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct522Data.rowDescriptor[oldIndex r]?.getD (0,0)) at hd
 unfold sourceRow RR1296Direct522SourceShape.sourceRow
 rw [hd]
 rfl
#print axioms label523_flags
#print axioms label523_trits
#print axioms label523_back
#print axioms label523_n
#print axioms label523_rowCount
#print axioms label523_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
#print axioms desc_old
#print axioms sourceRow_old
end D6Direct523Source

