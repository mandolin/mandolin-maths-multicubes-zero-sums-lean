import RR1296Direct522SourceAll
import D6Direct529Data
import D6Direct528Source
namespace D6Direct529Source
open D6Direct529Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label529 : RRLabel := labelLinear (529:Fin 1296)
theorem label529_flags : (List.finRange 4).map (fun j => (label529.1 j).val)=flags := by decide +kernel
theorem label529_trits : (List.finRange 4).map (fun j => (label529.2 j).val)=trits := by decide +kernel
theorem label529_back : (RR1296OriginalLabelInverse.code label529).val=529 := by decide +kernel
theorem label529_n : rrN label529=17 := by decide +kernel
theorem label529_rowCount : nfixSource label529=24 := by decide +kernel
theorem label529_colCount : rrColumnCount (rrN label529)=48 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label529 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label529) := by decide +kernel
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
theorem fast_col1 (j:Fin 48) : fastColumn 1 j.val=masterIndex 529 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 48) : fastColumn 0 j.val=masterIndex 529 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 48) : fastColumn g j.val=masterIndex 529 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 529 g j.val=masterIndex 529 0 j.val := by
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
#print axioms label529_flags
#print axioms label529_trits
#print axioms label529_back
#print axioms label529_n
#print axioms label529_rowCount
#print axioms label529_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
def oldIndex (r:Nat):Nat := if r<9 then r else r-1
def newCol (g j:Nat):Nat :=
 (if j<17 then j else if j<32 then j+1 else j+2)+(if g=1 then 1 else 0)
theorem newCol_injective (g a b:Nat)(h:newCol g a=newCol g b):a=b:=by
 by_cases hg:g=1 <;> by_cases ha:a<17 <;> by_cases hb:b<17 <;> by_cases ha2:a<32 <;> by_cases hb2:b<32 <;> simp [newCol,hg,ha,hb,ha2,hb2] at h <;> omega
theorem newCol_lt (g j:Nat)(hj:j<45):newCol g j<48:=by
 by_cases hg:g=1 <;> by_cases h1:j<17 <;> by_cases h2:j<32 <;> simp [newCol,hg,h1,h2] <;> omega
theorem desc_old (r:Fin 24):r.val≠9→r.val<22→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct528Data.rowDescriptor[oldIndex r.val]?.getD (0,0)):=by
 revert r;decide +kernel
theorem fast_col_shift1 (j:Fin 45):fastColumn 1 (newCol 1 j.val)=D6Direct528Source.fastColumn 1 j.val:=by
 revert j;decide +kernel
theorem fast_col_shift0 (j:Fin 45):fastColumn 0 (newCol 0 j.val)=D6Direct528Source.fastColumn 0 j.val:=by
 revert j;decide +kernel
theorem fast_col_shift (g j:Nat)(hj:j<45):fastColumn g (newCol g j)=D6Direct528Source.fastColumn g j:=by
 by_cases h:g=1
 · subst g;exact fast_col_shift1 ⟨j,hj⟩
 · have A:newCol g j=newCol 0 j:=by simp [newCol,h]
   rw [A]
   have B:fastColumn g (newCol 0 j)=fastColumn 0 (newCol 0 j):=by simp [fastColumn,h]
   have C:D6Direct528Source.fastColumn g j=D6Direct528Source.fastColumn 0 j:=by simp [D6Direct528Source.fastColumn,h]
   rw [B,C]
   exact fast_col_shift0 ⟨j,hj⟩
theorem sourceRow_old (r j:Nat)(hr:r<22)(h9:r≠9)(hj:j<45):
 sourceRow r (newCol (rowDescriptor[r]?.getD (0,0)).1 j)=D6Direct528Source.sourceRow (oldIndex r) j:=by
 have hd:=desc_old ⟨r,by omega⟩ h9 hr
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct528Data.rowDescriptor[oldIndex r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct528Source.sourceRow
 dsimp
 rw [fast_col_shift _ j hj]
 rw [hd]
#print axioms newCol_injective
#print axioms newCol_lt
#print axioms desc_old
#print axioms fast_col_shift
#print axioms sourceRow_old
end D6Direct529Source