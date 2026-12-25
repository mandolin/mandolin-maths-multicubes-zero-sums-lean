import D6Direct564SourceAll
import D6Direct537SourceAll
import D6Direct562OriginalDense
import D6Direct536OriginalDense
import D6Direct554SourceAll
import RR1296Direct522SourceAll
import D6Direct565Data
import D6SourceWidenExisting
import D6Direct535OriginalDense
import D6Direct533OriginalDense
import D6Direct534OriginalDense
import D6Direct532OriginalDense
import D6Direct529SourceReuseCore
namespace D6Direct565Source
open D6Direct565Data D6DirectWeightedBasisCore D6InjectiveRing
open RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def label562 : RRLabel := labelLinear (565:Fin 1296)
theorem label562_flags : (List.finRange 4).map (fun j => (label562.1 j).val)=flags := by decide +kernel
theorem label562_trits : (List.finRange 4).map (fun j => (label562.2 j).val)=trits := by decide +kernel
theorem label562_back : (RR1296OriginalLabelInverse.code label562).val=565 := by decide +kernel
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
theorem fast_col1 (j:Fin 54) : fastColumn 1 j.val=masterIndex 565 1 j.val := by
  revert j; decide +kernel
theorem fast_col0 (j:Fin 54) : fastColumn 0 j.val=masterIndex 565 0 j.val := by
  revert j; decide +kernel
theorem fast_col (g:Nat) (j:Fin 54) : fastColumn g j.val=masterIndex 565 g j.val := by
  by_cases h:g=1
  · subst g; exact fast_col1 j
  · have A:fastColumn g j.val=fastColumn 0 j.val := by simp [fastColumn,h]
    have B:masterIndex 565 g j.val=masterIndex 565 0 j.val := by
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
theorem fast_widen (g j:Nat)(hj:j<51):fastColumn g (D6SourceWidenCore.newCol 18 g j)=D6Direct536Source.fastColumn g j:=D6Direct562Source.fast_widen g j hj
def perm (r:Nat):Nat:=if r<12 then r else if r=12 then 28 else if r=13 then 29 else if r<30 then r-2 else r
theorem perm_lt (r:Nat)(hr:r<30):perm r<30:=by unfold perm;split <;>  (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
theorem perm_inj (r c:Nat)(H:perm r=perm c):r=c:=by unfold perm at H;split at H <;>  (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> (try split at H) <;> omega
theorem perm_eq (r c:Nat):(perm r=perm c)↔r=c:=by constructor;exact perm_inj r c;intro h;rw [h]
theorem perm_range:((List.range 30).map perm).Perm (List.range 30):=by decide +kernel
theorem desc_old (r:Fin 30):(r.val≠12∧r.val≠13)→(rowDescriptor[r.val]?.getD (0,0))=(D6Direct562Data.rowDescriptor[perm r.val]?.getD (0,0)):=by revert r;decide +kernel
theorem sourceRow_old (r j:Nat)(hr:r<30)(h:(r≠12∧r≠13)):sourceRow r j=D6Direct562Source.sourceRow (perm r) j:=by
 have hd:=desc_old ⟨r,hr⟩ h
 change (rowDescriptor[r]?.getD (0,0))=(D6Direct562Data.rowDescriptor[perm r]?.getD (0,0)) at hd
 unfold sourceRow D6Direct562Source.sourceRow
 rw [hd];rfl
theorem rows_old (r:Nat)(hr:r<30)(h:(r≠12∧r≠13)):(rows[r]?.getD [])=(D6Direct562Data.rows[perm r]?.getD []):=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=27 ∨ r=28 ∨ r=29:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
 · rw [H];rfl
theorem source_old (r j:Nat)(hr:r<30)(hj:j<54)(h:(r≠12∧r≠13)):rowAt r j=sourceRow r j:=by
 unfold rowAt
 rw [rows_old r hr h]
 have H:=D6Direct562OriginalDense.rowAt_source (perm r) j (perm_lt r hr) hj
 unfold D6Direct562Data.rowAt at H
 rw [H,sourceRow_old r j hr h]
#print axioms fast_widen
#print axioms perm_range
#print axioms perm_inj
#print axioms source_old
end D6Direct565Source
