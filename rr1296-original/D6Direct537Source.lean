import RR1296Direct522SourceAll
import D6Direct537Data
import D6SourceWidenExisting
import D6Direct536SourceAll
import D6Direct530OriginalDense
import D6Direct529SourceReuseCore
namespace D6Direct537Source
open D6Direct537Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label537 : RRLabel := labelLinear (537:Fin 1296)
theorem label537_flags : (List.finRange 4).map (fun j => (label537.1 j).val)=flags := by decide +kernel
theorem label537_trits : (List.finRange 4).map (fun j => (label537.2 j).val)=trits := by decide +kernel
theorem label537_back : (RR1296OriginalLabelInverse.code label537).val=537 := by decide +kernel
theorem label537_n : rrN label537=18 := by decide +kernel
theorem label537_rowCount : nfixSource label537=27 := by decide +kernel
theorem label537_colCount : rrColumnCount (rrN label537)=51 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label537 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label537) := by decide +kernel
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
theorem fast_col1 (j:Fin 51) : fastColumn 1 j.val=masterIndex 537 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 51) : fastColumn 0 j.val=masterIndex 537 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 51) : fastColumn g j.val=masterIndex 537 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 537 g j.val=masterIndex 537 0 j.val := by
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
#print axioms label537_flags
#print axioms label537_trits
#print axioms label537_back
#print axioms label537_n
#print axioms label537_rowCount
#print axioms label537_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
def oldIndex (r:Nat):Nat := if r<9 then r else if r<11 then r+2 else r
def reused (r:Nat):Prop:=r<11 ∨ (13≤r∧r<27)
theorem desc_old (r:Fin 27):reused r.val→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct536Data.rowDescriptor[oldIndex r.val]?.getD (0,0)):=by
 unfold reused
 revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<27)(h:r<11 ∨ (13≤r∧r<27)):sourceRow r j=D6Direct536Source.sourceRow (oldIndex r) j:=by
 have hd:=desc_old ⟨r,hr⟩ h
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct536Data.rowDescriptor[oldIndex r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct536Source.sourceRow
 rw [hd]
 rfl
theorem fast_widen (g j:Nat)(hj:j<48):fastColumn g (D6SourceWidenCore.newCol 17 g j)=D6Direct530Source.fastColumn g j:=by
 have H:=D6Direct536Source.fast_widen g j hj
 change fastColumn g (D6SourceWidenCore.newCol 17 g j)=D6Direct530Source.fastColumn g j at H
 exact H
#print axioms desc_old
#print axioms sourceRow_old
#print axioms fast_widen
end D6Direct537Source