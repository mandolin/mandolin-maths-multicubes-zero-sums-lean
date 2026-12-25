import D5FixedTableShared
import D5MasterIndexCore
import D5FullFixedLabel1
import D5FullFixedLabel2
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace D5PinnedSourceBindingCore
-- Original source RRLabel, labelAt/labelLinear, rrMonomials and masterMon,
-- with separate namespace to avoid collisions with eventual Mathlib main import.
abbrev RRLabel := (Fin 4 → Fin 2) × (Fin 4 → Fin 3)
def labelAt (m:Fin 16)(t:Fin 81):RRLabel:=
 (fun j=>⟨m.val/2^j.val%2,by omega⟩,fun j=>⟨t.val/3^j.val%3,by omega⟩)
def labelLinear (k:Fin 1296):RRLabel:=
 labelAt ⟨k.val/81,by have h:=k.isLt;omega⟩ ⟨k.val%81,by omega⟩
def pinnedWeight (b:RRLabel):Nat :=
 3*(b.1 0).val+3*(b.1 1).val+6*(b.1 2).val+6*(b.1 3).val+
 (b.2 0).val+2*(b.2 1).val+4*(b.2 2).val+4*(b.2 3).val
def pinnedH (b:RRLabel):Nat := (11+pinnedWeight b)/3
def pinnedN (b:RRLabel):Nat := 6+(11+pinnedWeight b)/3
def pinnedL (b:RRLabel):Nat := 3*pinnedH b-9-pinnedWeight b
def pinnedMonomials (n:Nat):List (Nat×Nat) :=
 (List.range 3).flatMap fun b=>(List.range (n-2*b+1)).map fun a=>(a,b)
def pinnedMasterMon (j:Fin 66):Nat×Nat := (pinnedMonomials 23).getD j.val (0,0)
def picked (n j:Nat):Nat×Nat := (pinnedMonomials n).getD j (0,0)
def adjusted (n g j:Nat):Nat×Nat :=
 let m:=picked n j
 (if g=1 then m.1+23-n else m.1,m.2)
theorem pinnedMonomials_eq_bounded : ∀ n:Fin 24, 9≤n.val →
 pinnedMonomials n.val=D5MasterIndexCore.rrMonomials n.val := by decide
theorem pinnedMonomials_eq (n:Nat)(hn:9≤n)(ht:n≤23):
 pinnedMonomials n=D5MasterIndexCore.rrMonomials n :=
 pinnedMonomials_eq_bounded ⟨n,by omega⟩ hn
theorem masterMon_eq : ∀ j:Fin 66,pinnedMasterMon j=D5MasterIndexCore.masterMon j := by decide
theorem pinned_master_injective (i j:Fin 66)(h:pinnedMasterMon i=pinnedMasterMon j):i=j := by
 apply D5MasterIndexCore.master_injective
 rw [←masterMon_eq i,←masterMon_eq j,h]
theorem pinned_master_choose (p:Nat×Nat)(h:∃j:Fin 66,pinnedMasterMon j=p):
 (Classical.choose h).val=D5MasterIndexCore.indexOf p := by
 apply D5MasterIndexCore.selected_index
 rw [←masterMon_eq]
 exact Classical.choose_spec h
theorem adjusted_eq (n g j:Nat)(hn:9≤n)(ht:n≤23) :
 adjusted n g j=D5MasterIndexCore.adjusted n (decide (g=1)) j := by
 unfold adjusted picked D5MasterIndexCore.adjusted
 rw [pinnedMonomials_eq n hn ht,List.getD_eq_getElem?_getD]
 by_cases hg:g=1 <;> simp [hg]
-- Original literal source numerators for the two used groups; their source den = ![1,1].
namespace Group4
def numerators : Array (Array (Array Int)) := #[
#[#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],
#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[1,0,0,0,0,0],#[-1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]]
]
end Group4
namespace Group8
def numerators : Array (Array (Array Int)) := #[
#[#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]],
#[#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[1,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0],#[0,0,0,0,0,0]]
]
end Group8
def get {α:Type}[Inhabited α](a:Array α)(i:Nat):α := a[i]?.getD default
def rawNum (g h j k:Nat):Int :=
 if g=4 then get (get (get Group4.numerators (h%2)) j) k
 else if g=8 then get (get (get Group8.numerators (h%2)) j) k
 else 0
def rawDen (g h:Nat):Nat := if g=4 ∨ g=8 then get (#[1,1]:Array Nat) (h%2) else 0
def fixedStep (g:Fin 9):Nat := get (#[3,3,6,6,1,2,4,4,1]:Array Nat) g.val
def selectedRows (b:RRLabel)(g:Fin 9):Nat :=
 if h:g.val<4 then fixedStep g*(b.1 ⟨g.val,h⟩).val
 else if h:g.val<8 then fixedStep g*(b.2 ⟨g.val-4,by omega⟩).val
 else pinnedL b
def fixedDescriptors (b:RRLabel):List (Nat×Nat) :=
 (List.finRange 9).flatMap fun g=>(List.range (selectedRows b g)).map fun h=>(g.val,h)
def fdesc (k:Fin 1296)(r:Nat):Nat×Nat := (fixedDescriptors (labelLinear k)).getD r (0,0)
def srcIndex (k:Fin 1296)(r j:Nat):Nat :=
 D5MasterIndexCore.indexOf (adjusted (pinnedN (labelLinear k)) (fdesc k r).1 j)
def srcNum (k:Fin 1296)(r j h:Nat):Int :=
 rawNum (fdesc k r).1 (fdesc k r).2 (srcIndex k r j) h
def srcDen (k:Fin 1296)(r:Nat):Nat := rawDen (fdesc k r).1 (fdesc k r).2
def srcW (k:Fin 1296)(j:Nat):Nat :=
 let m:=picked (pinnedN (labelLinear k)) j
 2^m.1*32^m.2
theorem actual_shape1 : pinnedN (labelLinear 1)=10 ∧ fixedDescriptors (labelLinear 1)=[(4,0),(8,0),(8,1)] ∧
 (pinnedMonomials (pinnedN (labelLinear 1))).length=27 := by decide
theorem actual_shape2 : pinnedN (labelLinear 2)=10 ∧ fixedDescriptors (labelLinear 2)=[(4,0),(4,1),(8,0)] ∧
 (pinnedMonomials (pinnedN (labelLinear 2))).length=27 := by decide
theorem actual_Fnum1 : (List.range 3).all (fun r=>(List.range 27).all fun j=>(List.range 6).all fun h=>
 srcNum 1 r j h == D5FullFixedLabel1.f r j h)=true := by decide
theorem actual_Fnum2 : (List.range 3).all (fun r=>(List.range 27).all fun j=>(List.range 6).all fun h=>
 srcNum 2 r j h == D5FullFixedLabel2.f r j h)=true := by decide
theorem actual_Fden1 : (List.range 3).all (fun r=>srcDen 1 r == D5FullFixedLabel1.den r)=true := by decide
theorem actual_Fden2 : (List.range 3).all (fun r=>srcDen 2 r == D5FullFixedLabel2.den r)=true := by decide
theorem actual_W1 : (List.range 27).all (fun j=>srcW 1 j == D5FullFixedLabel1.w j)=true := by decide
theorem actual_W2 : (List.range 27).all (fun j=>srcW 2 j == D5FullFixedLabel2.w j)=true := by decide
theorem srcNum_eq1 (r j h:Nat)(hr:r<3)(hj:j<27)(hh:h<6):
 srcNum 1 r j h=D5FullFixedLabel1.f r j h := by
 have A:=(List.all_eq_true.mp actual_Fnum1) r (List.mem_range.mpr hr)
 have B:=(List.all_eq_true.mp A) j (List.mem_range.mpr hj)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa only [beq_iff_eq] using C
theorem srcNum_eq2 (r j h:Nat)(hr:r<3)(hj:j<27)(hh:h<6):
 srcNum 2 r j h=D5FullFixedLabel2.f r j h := by
 have A:=(List.all_eq_true.mp actual_Fnum2) r (List.mem_range.mpr hr)
 have B:=(List.all_eq_true.mp A) j (List.mem_range.mpr hj)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa only [beq_iff_eq] using C
theorem srcDen_eq1 (r:Nat)(hr:r<3): srcDen 1 r=D5FullFixedLabel1.den r := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_Fden1) r (List.mem_range.mpr hr)
theorem srcDen_eq2 (r:Nat)(hr:r<3): srcDen 2 r=D5FullFixedLabel2.den r := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_Fden2) r (List.mem_range.mpr hr)
theorem srcW_eq1 (j:Nat)(hj:j<27):srcW 1 j=D5FullFixedLabel1.w j := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_W1) j (List.mem_range.mpr hj)
theorem srcW_eq2 (j:Nat)(hj:j<27):srcW 2 j=D5FullFixedLabel2.w j := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_W2) j (List.mem_range.mpr hj)
def srcRaw (k:Fin 1296)(r j h:Nat):Rat := (srcNum k r j h:Rat)/(srcDen k r:Rat)
theorem srcRaw_eq1 (r j h:Nat)(hr:r<3)(hj:j<27)(hh:h<6):
 srcRaw 1 r j h=(D5FullFixedLabel1.f r j h:Rat)/(D5FullFixedLabel1.den r:Rat) := by
 unfold srcRaw
 rw [srcNum_eq1 r j h hr hj hh,srcDen_eq1 r hr]
theorem srcRaw_eq2 (r j h:Nat)(hr:r<3)(hj:j<27)(hh:h<6):
 srcRaw 2 r j h=(D5FullFixedLabel2.f r j h:Rat)/(D5FullFixedLabel2.den r:Rat) := by
 unfold srcRaw
 rw [srcNum_eq2 r j h hr hj hh,srcDen_eq2 r hr]
#print axioms pinnedMonomials_eq_bounded
#print axioms pinnedMonomials_eq
#print axioms masterMon_eq
#print axioms pinned_master_injective
#print axioms pinned_master_choose
#print axioms adjusted_eq
#print axioms actual_shape1
#print axioms actual_shape2
#print axioms actual_Fnum1
#print axioms actual_Fnum2
#print axioms actual_Fden1
#print axioms actual_Fden2
#print axioms actual_W1
#print axioms actual_W2
#print axioms srcNum_eq1
#print axioms srcNum_eq2
#print axioms srcDen_eq1
#print axioms srcDen_eq2
#print axioms srcW_eq1
#print axioms srcW_eq2
#print axioms srcRaw_eq1
#print axioms srcRaw_eq2
end D5PinnedSourceBindingCore
