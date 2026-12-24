import RR1296Direct522SourceAll
import D6Direct533Data
import D6Direct532Source
import D6Direct530Source
namespace D6Direct533Source
open D6Direct533Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label533 : RRLabel := labelLinear (533:Fin 1296)
theorem label533_flags : (List.finRange 4).map (fun j => (label533.1 j).val)=flags := by decide +kernel
theorem label533_trits : (List.finRange 4).map (fun j => (label533.2 j).val)=trits := by decide +kernel
theorem label533_back : (RR1296OriginalLabelInverse.code label533).val=533 := by decide +kernel
theorem label533_n : rrN label533=17 := by decide +kernel
theorem label533_rowCount : nfixSource label533=24 := by decide +kernel
theorem label533_colCount : rrColumnCount (rrN label533)=48 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label533 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label533) := by decide +kernel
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
theorem fast_col1 (j:Fin 48) : fastColumn 1 j.val=masterIndex 533 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 48) : fastColumn 0 j.val=masterIndex 533 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 48) : fastColumn g j.val=masterIndex 533 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 533 g j.val=masterIndex 533 0 j.val := by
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
#print axioms label533_flags
#print axioms label533_trits
#print axioms label533_back
#print axioms label533_n
#print axioms label533_rowCount
#print axioms label533_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
def oldIndex (r:Nat):Nat := if r<10 then r else r-1
theorem desc_old (r:Fin 24):r.val≠10→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct532Data.rowDescriptor[oldIndex r.val]?.getD (0,0)):=by
 revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<24)(h10:r≠10):sourceRow r j=D6Direct532Source.sourceRow (oldIndex r) j:=by
 have hd:=desc_old ⟨r,hr⟩ h10
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct532Data.rowDescriptor[oldIndex r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct532Source.sourceRow
 rw [hd]
 rfl
theorem sourceRow_inserted (j:Nat):sourceRow 10 j=D6Direct530Source.sourceRow 10 j:=by
 unfold sourceRow D6Direct530Source.sourceRow
 rfl
#print axioms desc_old
#print axioms sourceRow_old
#print axioms sourceRow_inserted
end D6Direct533Source