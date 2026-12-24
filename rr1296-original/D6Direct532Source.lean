import RR1296Direct522SourceAll
import D6Direct532Data
import D6Direct529Source
import D6Direct530Source
import D6Direct531Source
namespace D6Direct532Source
open D6Direct532Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label532 : RRLabel := labelLinear (532:Fin 1296)
theorem label532_flags : (List.finRange 4).map (fun j => (label532.1 j).val)=flags := by decide +kernel
theorem label532_trits : (List.finRange 4).map (fun j => (label532.2 j).val)=trits := by decide +kernel
theorem label532_back : (RR1296OriginalLabelInverse.code label532).val=532 := by decide +kernel
theorem label532_n : rrN label532=17 := by decide +kernel
theorem label532_rowCount : nfixSource label532=24 := by decide +kernel
theorem label532_colCount : rrColumnCount (rrN label532)=48 := by decide +kernel
theorem rowDescriptors_source : rowDescriptor.toList=fixedDescriptors label532 := by decide +kernel
theorem monomials_source : mon.toList=rrMonomials (rrN label532) := by decide +kernel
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
theorem fast_col1 (j:Fin 48) : fastColumn 1 j.val=masterIndex 532 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 48) : fastColumn 0 j.val=masterIndex 532 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 48) : fastColumn g j.val=masterIndex 532 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 532 g j.val=masterIndex 532 0 j.val := by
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
#print axioms label532_flags
#print axioms label532_trits
#print axioms label532_back
#print axioms label532_n
#print axioms label532_rowCount
#print axioms label532_colCount
#print axioms rowDescriptors_source
#print axioms monomials_source
#print axioms denom_source
#print axioms denom_nonzero
#print axioms fast_col1
#print axioms fast_col0
#print axioms fast_col
#print axioms weight_source
open D6Direct529Source (newCol)
def oldIndex (r:Nat):Nat:=if r<10 then r else if r<14 then r+5 else r+1
def reused (r:Nat):Prop:=r<14 ∨ (18≤r∧r<23)
theorem desc_old (r:Fin 24):reused r.val→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct530Data.rowDescriptor[oldIndex r.val]?.getD (0,0)):=by
 unfold reused
 revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<24)(h:r<14 ∨ (18≤r∧r<23)):sourceRow r j=D6Direct530Source.sourceRow (oldIndex r) j:=by
 have hd:=desc_old ⟨r,hr⟩ h
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct530Data.rowDescriptor[oldIndex r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct530Source.sourceRow
 rw [hd]
 rfl
theorem widened_desc (r:Fin 24):14≤r.val→r.val<18→(rowDescriptor[r.val]?.getD (0,0))=(6,r.val-10) ∧ (D6Direct531Data.rowDescriptor[r.val-1]?.getD (0,0))=(6,r.val-10):=by
 revert r;decide +kernel
theorem sourceRow_widened (r j:Nat)(hr:14≤r)(hrt:r<18)(hj:j<45):
 sourceRow r (newCol 0 j)=D6Direct531Source.sourceRow (r-1) j:=by
 have hd:=widened_desc ⟨r,by omega⟩ hr hrt
 change (rowDescriptor[r]?.getD (0,0))=(6,r-10) ∧ (D6Direct531Data.rowDescriptor[r-1]?.getD (0,0))=(6,r-10) at hd
 unfold sourceRow D6Direct531Source.sourceRow
 rw [hd.1,hd.2]
 have H:=D6Direct529Source.fast_col_shift 6 j hj
 change fastColumn 6 (newCol 0 j)=D6Direct531Source.fastColumn 6 j at H
 dsimp only [Prod.fst,Prod.snd]
 rw [H]
#print axioms desc_old
#print axioms sourceRow_old
#print axioms widened_desc
#print axioms sourceRow_widened
end D6Direct532Source