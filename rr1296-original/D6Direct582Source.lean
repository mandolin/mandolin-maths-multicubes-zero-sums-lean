import D6Direct581SourceAll
import D6Direct580SourceAll
import D6Direct579SourceAll
import D6Direct576SourceAll
import D6Direct529SourceReuseCore
import D6Direct578SourceAll
import D6Direct577SourceAll
import D6Direct575SourceAll
import D6Direct575SourceAll
import D6Direct576SourceAll
import D6Direct575SourceAll
import D6Direct574SourceAll
import D6Direct573SourceAll
import D6Direct572SourceAll
import D6Direct571SourceAll
import D6Direct568SourceAll
import D6Direct529SourceReuseCore
import D6Direct570SourceAll
import D6Direct569SourceAll
import D6SourceWidenExisting
import RR1296Direct522SourceAll
import D6Direct582Data
namespace D6Direct582Source
open D6Direct582Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label582 : RRLabel := labelLinear (582:Fin 1296)
theorem label582_flags : (List.finRange 4).map (fun j => (label582.1 j).val)=flags := by decide +kernel
theorem label582_trits : (List.finRange 4).map (fun j => (label582.2 j).val)=trits := by decide +kernel
theorem label582_back : (RR1296OriginalLabelInverse.code label582).val=582 := by decide +kernel
theorem label582_n : rrN label582=16 := by decide +kernel
theorem label582_rowCount : nfixSource label582=21 := by decide +kernel
theorem label582_colCount : rrColumnCount (rrN label582)=45 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label582 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label582) := by decide +kernel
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
theorem fast_col1 (j:Fin 45) : fastColumn 1 j.val=masterIndex 582 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 45) : fastColumn 0 j.val=masterIndex 582 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 45) : fastColumn g j.val=masterIndex 582 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 582 g j.val=masterIndex 582 0 j.val := by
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
#print axioms label582_flags
#print axioms label582_trits
#print axioms label582_back
#print axioms label582_n
#print axioms label582_rowCount
#print axioms label582_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
end D6Direct582Source
