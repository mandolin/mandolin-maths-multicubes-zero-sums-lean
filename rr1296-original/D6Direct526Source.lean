import RR1296Direct522SourceAll
import D6Direct526Data
import D6Direct525Source
namespace D6Direct526Source
open D6Direct526Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label526 : RRLabel := labelLinear (526:Fin 1296)
theorem label526_flags : (List.finRange 4).map (fun j => (label526.1 j).val)=flags := by decide +kernel
theorem label526_trits : (List.finRange 4).map (fun j => (label526.2 j).val)=trits := by decide +kernel
theorem label526_back : (RR1296OriginalLabelInverse.code label526).val=526 := by decide +kernel
theorem label526_n : rrN label526=16 := by decide +kernel
theorem label526_rowCount : nfixSource label526=21 := by decide +kernel
theorem label526_colCount : rrColumnCount (rrN label526)=45 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label526 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label526) := by decide +kernel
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
theorem fast_col1 (j:Fin 45) : fastColumn 1 j.val=masterIndex 526 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 45) : fastColumn 0 j.val=masterIndex 526 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 45) : fastColumn g j.val=masterIndex 526 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 526 g j.val=masterIndex 526 0 j.val := by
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
#print axioms label526_flags
#print axioms label526_trits
#print axioms label526_back
#print axioms label526_n
#print axioms label526_rowCount
#print axioms label526_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
def oldIndex (r:Nat):Nat := if r<9 then r else r-1
theorem desc_old (r:Fin 21):r.val≠9→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct525Data.rowDescriptor[oldIndex r.val]?.getD (0,0)):=by
 revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<21)(h9:r≠9):sourceRow r j=D6Direct525Source.sourceRow (oldIndex r) j:=by
 have hd:=desc_old ⟨r,hr⟩ h9
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct525Data.rowDescriptor[oldIndex r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct525Source.sourceRow
 rw [hd]
 rfl
theorem sourceRow_inserted (j:Nat):sourceRow 9 j=D6Direct524Source.sourceRow 9 j:=by
 unfold sourceRow D6Direct524Source.sourceRow
 rfl
#print axioms sourceRow_inserted
#print axioms desc_old
#print axioms sourceRow_old
end D6Direct526Source

