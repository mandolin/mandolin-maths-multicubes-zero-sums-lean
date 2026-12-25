import D6Direct536OriginalDense
import D6Direct554SourceAll
import RR1296Direct522SourceAll
import D6Direct562Data
import D6SourceWidenExisting
import D6Direct535OriginalDense
import D6Direct533OriginalDense
import D6Direct534OriginalDense
import D6Direct532OriginalDense
import D6Direct529SourceReuseCore
namespace D6Direct562Source
open D6Direct562Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label562 : RRLabel := labelLinear (562:Fin 1296)
theorem label562_flags : (List.finRange 4).map (fun j => (label562.1 j).val)=flags := by decide +kernel
theorem label562_trits : (List.finRange 4).map (fun j => (label562.2 j).val)=trits := by decide +kernel
theorem label562_back : (RR1296OriginalLabelInverse.code label562).val=562 := by decide +kernel
theorem label562_n : rrN label562=19 := by decide +kernel
theorem label562_rowCount : nfixSource label562=30 := by decide +kernel
theorem label562_colCount : rrColumnCount (rrN label562)=54 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label562 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label562) := by decide +kernel
theorem denom_source (r:Fin 30) :
  rowDen[r.val]?.getD 0=RR1296RawMotherExtract.denominator
    (rowDescriptor[r.val]?.getD (0,0)).1 (rowDescriptor[r.val]?.getD (0,0)).2 := by
  revert r; decide +kernel
theorem denom_nonzero (r:Fin 30) : rowDen[r.val]?.getD 0≠0 := by
  revert r; decide +kernel
def fastColumn (g j:Nat) : Nat :=
  let m := mon[j]?.getD (0,0)
  let shift := if g=1 then 4 else 0
  m.1+shift+(if m.2=0 then 0 else if m.2=1 then 24 else 46)
theorem fast_col1 (j:Fin 54) : fastColumn 1 j.val=masterIndex 562 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 54) : fastColumn 0 j.val=masterIndex 562 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 54) : fastColumn g j.val=masterIndex 562 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 562 g j.val=masterIndex 562 0 j.val := by
      unfold masterIndex adjustedMonomial
      simp [h]
    exact A.trans ((fast_col0 j).trans B.symm)
def sourceRow (r j:Nat) : Six Int :=
  let d := rowDescriptor[r]?.getD (0,0)
  let c := fastColumn d.1 j
  let f := RR1296RawMotherExtract.numerator d.1 d.2 c
  ⟨⟨f 0,f 1,f 2⟩,⟨f 3,f 4,f 5⟩⟩
theorem weight_source (j:Fin 54) :
    weightAt j.val=(2:Int)^(mon[j.val]?.getD (0,0)).1*32^(mon[j.val]?.getD (0,0)).2 := by
  revert j;decide +kernel
#print axioms label562_flags
#print axioms label562_trits
#print axioms label562_back
#print axioms label562_n
#print axioms label562_rowCount
#print axioms label562_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
theorem fast19_0 (j:Fin 54):D6SourceWidenCore.fast 19 0 j.val=fastColumn 0 j.val:=by revert j;decide +kernel
theorem fast19_1 (j:Fin 54):D6SourceWidenCore.fast 19 1 j.val=fastColumn 1 j.val:=by revert j;decide +kernel
theorem fast19 (g j:Nat)(hj:j<54):D6SourceWidenCore.fast 19 g j=fastColumn g j:=by
 by_cases h:g=1
 · subst g;exact fast19_1 ⟨j,hj⟩
 · have A:D6SourceWidenCore.fast 19 g j=D6SourceWidenCore.fast 19 0 j:=by simp [D6SourceWidenCore.fast,h]
   have B:fastColumn g j=fastColumn 0 j:=by simp [fastColumn,h]
   rw [A,B];exact fast19_0 ⟨j,hj⟩
theorem fast18_0 (j:Fin 51):D6SourceWidenCore.fast 18 0 j.val=D6Direct536Source.fastColumn 0 j.val:=by revert j;decide +kernel
theorem fast18_1 (j:Fin 51):D6SourceWidenCore.fast 18 1 j.val=D6Direct536Source.fastColumn 1 j.val:=by revert j;decide +kernel
theorem fast18 (g j:Nat)(hj:j<51):D6SourceWidenCore.fast 18 g j=D6Direct536Source.fastColumn g j:=by
 by_cases h:g=1
 · subst g;exact fast18_1 ⟨j,hj⟩
 · have A:D6SourceWidenCore.fast 18 g j=D6SourceWidenCore.fast 18 0 j:=by simp [D6SourceWidenCore.fast,h]
   have B:D6Direct536Source.fastColumn g j=D6Direct536Source.fastColumn 0 j:=by simp [D6Direct536Source.fastColumn,h]
   rw [A,B];exact fast18_0 ⟨j,hj⟩
theorem fast_widen (g j:Nat)(hj:j<51):fastColumn g (D6SourceWidenCore.newCol 18 g j)=D6Direct536Source.fastColumn g j:=by
 have ht:=D6SourceWidenCore.newCol_lt 18 g j hj
 rw [←fast19 g _ ht,D6SourceWidenCore.fast_widen 18 g j (by decide) (by decide)]
 exact fast18 g j hj
#print axioms fast19
#print axioms fast18
#print axioms fast_widen
end D6Direct562Source
