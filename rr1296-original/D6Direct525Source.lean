import RR1296Direct522SourceAll
import D6Direct525Data
import D6Direct524Source
namespace D6Direct525Source
open D6Direct525Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label525 : RRLabel := labelLinear (525:Fin 1296)
theorem label525_flags : (List.finRange 4).map (fun j => (label525.1 j).val)=flags := by decide +kernel
theorem label525_trits : (List.finRange 4).map (fun j => (label525.2 j).val)=trits := by decide +kernel
theorem label525_back : (RR1296OriginalLabelInverse.code label525).val=525 := by decide +kernel
theorem label525_n : rrN label525=16 := by decide +kernel
theorem label525_rowCount : nfixSource label525=21 := by decide +kernel
theorem label525_colCount : rrColumnCount (rrN label525)=45 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label525 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label525) := by decide +kernel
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
theorem fast_col1 (j:Fin 45) : fastColumn 1 j.val=masterIndex 525 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 45) : fastColumn 0 j.val=masterIndex 525 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 45) : fastColumn g j.val=masterIndex 525 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 525 g j.val=masterIndex 525 0 j.val := by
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
#print axioms label525_flags
#print axioms label525_trits
#print axioms label525_back
#print axioms label525_n
#print axioms label525_rowCount
#print axioms label525_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
theorem desc_old (r:Fin 21):r.val≠9→r.val≠10→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct524Data.rowDescriptor[r.val]?.getD (0,0)):=by
 revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<21)(h9:r≠9)(h10:r≠10):sourceRow r j=D6Direct524Source.sourceRow r j:=by
 have hd:=desc_old ⟨r,hr⟩ h9 h10
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct524Data.rowDescriptor[r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct524Source.sourceRow
 rw [hd]
 rfl
#print axioms desc_old
#print axioms sourceRow_old
end D6Direct525Source

