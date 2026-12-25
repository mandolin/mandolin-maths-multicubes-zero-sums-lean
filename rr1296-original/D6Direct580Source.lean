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
import D6Direct580Data
namespace D6Direct580Source
open D6Direct580Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label580 : RRLabel := labelLinear (580:Fin 1296)
theorem label580_flags : (List.finRange 4).map (fun j => (label580.1 j).val)=flags := by decide +kernel
theorem label580_trits : (List.finRange 4).map (fun j => (label580.2 j).val)=trits := by decide +kernel
theorem label580_back : (RR1296OriginalLabelInverse.code label580).val=580 := by decide +kernel
theorem label580_n : rrN label580=16 := by decide +kernel
theorem label580_rowCount : nfixSource label580=21 := by decide +kernel
theorem label580_colCount : rrColumnCount (rrN label580)=45 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label580 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label580) := by decide +kernel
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
theorem fast_col1 (j:Fin 45) : fastColumn 1 j.val=masterIndex 580 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 45) : fastColumn 0 j.val=masterIndex 580 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 45) : fastColumn g j.val=masterIndex 580 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 580 g j.val=masterIndex 580 0 j.val := by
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
#print axioms label580_flags
#print axioms label580_trits
#print axioms label580_back
#print axioms label580_n
#print axioms label580_rowCount
#print axioms label580_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
theorem fast16_0 (j:Fin 45):D6SourceWidenCore.fast 16 0 j.val=fastColumn 0 j.val:=by revert j;decide +kernel
theorem fast16_1 (j:Fin 45):D6SourceWidenCore.fast 16 1 j.val=fastColumn 1 j.val:=by revert j;decide +kernel
theorem old_fast15_0 (j:Fin 42):D6SourceWidenCore.fast 15 0 j.val=D6Direct579Source.fastColumn 0 j.val:=by revert j;decide +kernel
theorem old_fast15_1 (j:Fin 42):D6SourceWidenCore.fast 15 1 j.val=D6Direct579Source.fastColumn 1 j.val:=by revert j;decide +kernel
theorem fast16 (g j:Nat)(hj:j<45):D6SourceWidenCore.fast 16 g j=fastColumn g j:=by
 by_cases h:g=1
 · subst g;exact fast16_1 ⟨j,hj⟩
 · have A:D6SourceWidenCore.fast 16 g j=D6SourceWidenCore.fast 16 0 j:=by simp [D6SourceWidenCore.fast,h]
   have B:fastColumn g j=fastColumn 0 j:=by simp [fastColumn,h]
   rw [A,B];exact fast16_0 ⟨j,hj⟩
theorem old_fast15 (g j:Nat)(hj:j<42):D6SourceWidenCore.fast 15 g j=D6Direct579Source.fastColumn g j:=by
 by_cases h:g=1
 · subst g;exact old_fast15_1 ⟨j,hj⟩
 · have A:D6SourceWidenCore.fast 15 g j=D6SourceWidenCore.fast 15 0 j:=by simp [D6SourceWidenCore.fast,h]
   have B:D6Direct579Source.fastColumn g j=D6Direct579Source.fastColumn 0 j:=by simp [D6Direct579Source.fastColumn,h]
   rw [A,B];exact old_fast15_0 ⟨j,hj⟩
theorem fast_widen (g j:Nat)(hj:j<42):fastColumn g (D6SourceWidenCore.newCol 15 g j)=D6Direct579Source.fastColumn g j:=by
 have ht:=D6SourceWidenCore.newCol_lt 15 g j hj
 rw [←fast16 g _ ht,D6SourceWidenCore.fast_widen 15 g j (by decide) (by decide)]
 exact old_fast15 g j hj
#print axioms fast16
#print axioms old_fast15
#print axioms fast_widen
end D6Direct580Source
