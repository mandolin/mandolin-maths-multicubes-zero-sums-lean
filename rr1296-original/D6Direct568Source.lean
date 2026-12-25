import D6Direct567SourceAll
import D6SourceWidenExisting
import RR1296Direct522SourceAll
import D6Direct568Data
namespace D6Direct568Source
open D6Direct568Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label568 : RRLabel := labelLinear (568:Fin 1296)
theorem label568_flags : (List.finRange 4).map (fun j => (label568.1 j).val)=flags := by decide +kernel
theorem label568_trits : (List.finRange 4).map (fun j => (label568.2 j).val)=trits := by decide +kernel
theorem label568_back : (RR1296OriginalLabelInverse.code label568).val=568 := by decide +kernel
theorem label568_n : rrN label568=14 := by decide +kernel
theorem label568_rowCount : nfixSource label568=15 := by decide +kernel
theorem label568_colCount : rrColumnCount (rrN label568)=39 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label568 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label568) := by decide +kernel
theorem denom_source (r:Fin 15) :
  rowDen[r.val]?.getD 0=RR1296RawMotherExtract.denominator
    (rowDescriptor[r.val]?.getD (0,0)).1 (rowDescriptor[r.val]?.getD (0,0)).2 := by
  revert r; decide +kernel
theorem denom_nonzero (r:Fin 15) : rowDen[r.val]?.getD 0≠0 := by
  revert r; decide +kernel
def fastColumn (g j:Nat) : Nat :=
  let m := mon[j]?.getD (0,0)
  let shift := if g=1 then 9 else 0
  m.1+shift+(if m.2=0 then 0 else if m.2=1 then 24 else 46)
theorem fast_col1 (j:Fin 39) : fastColumn 1 j.val=masterIndex 568 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 39) : fastColumn 0 j.val=masterIndex 568 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 39) : fastColumn g j.val=masterIndex 568 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 568 g j.val=masterIndex 568 0 j.val := by
      unfold masterIndex adjustedMonomial
      simp [h]
    exact A.trans ((fast_col0 j).trans B.symm)
def sourceRow (r j:Nat) : Six Int :=
  let d := rowDescriptor[r]?.getD (0,0)
  let c := fastColumn d.1 j
  let f := RR1296RawMotherExtract.numerator d.1 d.2 c
  ⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩
theorem weight_source (j:Fin 39) :
    weightAt j.val=(2:Int)^(mon[j.val]?.getD (0,0)).1*32^(mon[j.val]?.getD (0,0)).2 := by
  revert j;decide +kernel
#print axioms label568_flags
#print axioms label568_trits
#print axioms label568_back
#print axioms label568_n
#print axioms label568_rowCount
#print axioms label568_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
theorem fast14_0 (j:Fin 39):D6SourceWidenCore.fast 14 0 j.val=fastColumn 0 j.val:=by revert j;decide +kernel
theorem fast14_1 (j:Fin 39):D6SourceWidenCore.fast 14 1 j.val=fastColumn 1 j.val:=by revert j;decide +kernel
theorem old_fast13_0 (j:Fin 36):D6SourceWidenCore.fast 13 0 j.val=D6Direct567Source.fastColumn 0 j.val:=by revert j;decide +kernel
theorem old_fast13_1 (j:Fin 36):D6SourceWidenCore.fast 13 1 j.val=D6Direct567Source.fastColumn 1 j.val:=by revert j;decide +kernel
theorem fast14 (g j:Nat)(hj:j<39):D6SourceWidenCore.fast 14 g j=fastColumn g j:=by
 by_cases h:g=1
 · subst g;exact fast14_1 ⟨j,hj⟩
 · have A:D6SourceWidenCore.fast 14 g j=D6SourceWidenCore.fast 14 0 j:=by simp [D6SourceWidenCore.fast,h]
   have B:fastColumn g j=fastColumn 0 j:=by simp [fastColumn,h]
   rw [A,B];exact fast14_0 ⟨j,hj⟩
theorem old_fast13 (g j:Nat)(hj:j<36):D6SourceWidenCore.fast 13 g j=D6Direct567Source.fastColumn g j:=by
 by_cases h:g=1
 · subst g;exact old_fast13_1 ⟨j,hj⟩
 · have A:D6SourceWidenCore.fast 13 g j=D6SourceWidenCore.fast 13 0 j:=by simp [D6SourceWidenCore.fast,h]
   have B:D6Direct567Source.fastColumn g j=D6Direct567Source.fastColumn 0 j:=by simp [D6Direct567Source.fastColumn,h]
   rw [A,B];exact old_fast13_0 ⟨j,hj⟩
theorem fast_widen (g j:Nat)(hj:j<36):fastColumn g (D6SourceWidenCore.newCol 13 g j)=D6Direct567Source.fastColumn g j:=by
 have ht:=D6SourceWidenCore.newCol_lt 13 g j hj
 rw [←fast14 g _ ht,D6SourceWidenCore.fast_widen 13 g j (by decide) (by decide)]
 exact old_fast13 g j hj
#print axioms fast14
#print axioms old_fast13
#print axioms fast_widen
end D6Direct568Source
