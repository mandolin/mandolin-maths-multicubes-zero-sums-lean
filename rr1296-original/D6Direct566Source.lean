import D6Direct562OriginalDense
import D6Direct563SourceAll
import D6Direct564SourceAll
import D6Direct536OriginalDense
import D6Direct554SourceAll
import RR1296Direct522SourceAll
import D6Direct566Data
import D6SourceWidenExisting
import D6Direct535OriginalDense
import D6Direct533OriginalDense
import D6Direct534OriginalDense
import D6Direct532OriginalDense
import D6Direct529SourceReuseCore
namespace D6Direct566Source
open D6Direct566Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label566 : RRLabel := labelLinear (566:Fin 1296)
theorem label566_flags : (List.finRange 4).map (fun j => (label566.1 j).val)=flags := by decide +kernel
theorem label566_trits : (List.finRange 4).map (fun j => (label566.2 j).val)=trits := by decide +kernel
theorem label566_back : (RR1296OriginalLabelInverse.code label566).val=566 := by decide +kernel
theorem label566_n : rrN label566=20 := by decide +kernel
theorem label566_rowCount : nfixSource label566=33 := by decide +kernel
theorem label566_colCount : rrColumnCount (rrN label566)=57 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label566 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label566) := by decide +kernel
theorem denom_source (r:Fin 33) :
  rowDen[r.val]?.getD 0=RR1296RawMotherExtract.denominator
    (rowDescriptor[r.val]?.getD (0,0)).1 (rowDescriptor[r.val]?.getD (0,0)).2 := by
  revert r; decide +kernel
theorem denom_nonzero (r:Fin 33) : rowDen[r.val]?.getD 0≠0 := by
  revert r; decide +kernel
def fastColumn (g j:Nat) : Nat :=
  let m := mon[j]?.getD (0,0)
  let shift := if g=1 then 3 else 0
  m.1+shift+(if m.2=0 then 0 else if m.2=1 then 24 else 46)
theorem fast_col1 (j:Fin 57) : fastColumn 1 j.val=masterIndex 566 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 57) : fastColumn 0 j.val=masterIndex 566 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 57) : fastColumn g j.val=masterIndex 566 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 566 g j.val=masterIndex 566 0 j.val := by
      unfold masterIndex adjustedMonomial
      simp [h]
    exact A.trans ((fast_col0 j).trans B.symm)
def sourceRow (r j:Nat) : Six Int :=
  let d := rowDescriptor[r]?.getD (0,0)
  let c := fastColumn d.1 j
  let f := RR1296RawMotherExtract.numerator d.1 d.2 c
  ⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩
theorem weight_source (j:Fin 57) :
    weightAt j.val=(2:Int)^(mon[j.val]?.getD (0,0)).1*32^(mon[j.val]?.getD (0,0)).2 := by
  revert j;decide +kernel
#print axioms label566_flags
#print axioms label566_trits
#print axioms label566_back
#print axioms label566_n
#print axioms label566_rowCount
#print axioms label566_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
theorem fast20_0 (j:Fin 57):D6SourceWidenCore.fast 20 0 j.val=fastColumn 0 j.val:=by revert j;decide +kernel
theorem fast20_1 (j:Fin 57):D6SourceWidenCore.fast 20 1 j.val=fastColumn 1 j.val:=by revert j;decide +kernel
theorem fast20 (g j:Nat)(hj:j<57):D6SourceWidenCore.fast 20 g j=fastColumn g j:=by
 by_cases h:g=1
 · subst g;exact fast20_1 ⟨j,hj⟩
 · have A:D6SourceWidenCore.fast 20 g j=D6SourceWidenCore.fast 20 0 j:=by simp [D6SourceWidenCore.fast,h]
   have B:fastColumn g j=fastColumn 0 j:=by simp [fastColumn,h]
   rw [A,B];exact fast20_0 ⟨j,hj⟩
theorem fast_widen (g j:Nat)(hj:j<54):fastColumn g (D6SourceWidenCore.newCol 19 g j)=D6Direct562Source.fastColumn g j:=by
 have ht:=D6SourceWidenCore.newCol_lt 19 g j hj
 rw [←fast20 g _ ht,D6SourceWidenCore.fast_widen 19 g j (by decide) (by decide)]
 exact D6Direct562Source.fast19 g j hj
#print axioms fast20
#print axioms fast_widen
end D6Direct566Source
