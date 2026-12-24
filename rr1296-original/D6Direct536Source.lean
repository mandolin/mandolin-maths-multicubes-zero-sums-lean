import RR1296Direct522SourceAll
import D6Direct536Data
import D6SourceWidenExisting
import D6Direct535OriginalDense
import D6Direct533OriginalDense
import D6Direct534OriginalDense
import D6Direct532OriginalDense
import D6Direct529SourceReuseCore
namespace D6Direct536Source
open D6Direct536Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label536 : RRLabel := labelLinear (536:Fin 1296)
theorem label536_flags : (List.finRange 4).map (fun j => (label536.1 j).val)=flags := by decide +kernel
theorem label536_trits : (List.finRange 4).map (fun j => (label536.2 j).val)=trits := by decide +kernel
theorem label536_back : (RR1296OriginalLabelInverse.code label536).val=536 := by decide +kernel
theorem label536_n : rrN label536=18 := by decide +kernel
theorem label536_rowCount : nfixSource label536=27 := by decide +kernel
theorem label536_colCount : rrColumnCount (rrN label536)=51 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label536 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label536) := by decide +kernel
theorem denom_source (r:Fin 27) :
  rowDen[r.val]?.getD 0=RR1296RawMotherExtract.denominator
    (rowDescriptor[r.val]?.getD (0,0)).1 (rowDescriptor[r.val]?.getD (0,0)).2 := by
  revert r; decide +kernel
theorem denom_nonzero (r:Fin 27) : rowDen[r.val]?.getD 0≠0 := by
  revert r; decide +kernel
def fastColumn (g j:Nat) : Nat :=
  let m := mon[j]?.getD (0,0)
  let shift := if g=1 then 5 else 0
  m.1+shift+(if m.2=0 then 0 else if m.2=1 then 24 else 46)
theorem fast_col1 (j:Fin 51) : fastColumn 1 j.val=masterIndex 536 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 51) : fastColumn 0 j.val=masterIndex 536 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 51) : fastColumn g j.val=masterIndex 536 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 536 g j.val=masterIndex 536 0 j.val := by
      unfold masterIndex adjustedMonomial
      simp [h]
    exact A.trans ((fast_col0 j).trans B.symm)
def sourceRow (r j:Nat) : Six Int :=
  let d := rowDescriptor[r]?.getD (0,0)
  let c := fastColumn d.1 j
  let f := RR1296RawMotherExtract.numerator d.1 d.2 c
  ⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩
theorem weight_source (j:Fin 51) :
    weightAt j.val=(2:Int)^(mon[j.val]?.getD (0,0)).1*32^(mon[j.val]?.getD (0,0)).2 := by
  revert j;decide +kernel
#print axioms label536_flags
#print axioms label536_trits
#print axioms label536_back
#print axioms label536_n
#print axioms label536_rowCount
#print axioms label536_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
theorem fast_widen (g j:Nat)(hj:j<48):fastColumn g (D6SourceWidenCore.newCol 17 g j)=D6Direct535Source.fastColumn g j:=by
 have ht:=D6SourceWidenCore.newCol_lt 17 g j hj
 have E:=fast_col g ⟨D6SourceWidenCore.newCol 17 g j,ht⟩
 exact E.trans (D6SourceWidenExisting.actual_masterIndex536 g j hj)
#print axioms fast_widen
end D6Direct536Source