import D6Direct529Source
import D6Direct528OriginalDense
namespace D6Direct529SourceReuseCore
open D6DirectWeightedBasisCore D6Direct529Data D6Direct529Source RR1296Portable
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def hole (g k:Nat):Nat:= if g=1 then if k=0 then 0 else if k=1 then 18 else 34 else if k=0 then 17 else if k=1 then 33 else 47
def keepCol (g j:Nat):Bool:= !decide (j=hole g 0 ∨ j=hole g 1 ∨ j=hole g 2)
theorem keep_old (g:Nat)(j:Fin 45):keepCol g (newCol g j.val)=true:=by
 by_cases h:g=1
 · subst g;revert j;decide +kernel
 · have E:keepCol g (newCol g j.val)=keepCol 0 (newCol 0 j.val):=by simp [keepCol,hole,newCol,h]
   rw [E];clear E;revert j;decide +kernel
theorem lookup_filter_keep (p:Nat→Bool)(j:Nat)(hj:p j=true)(row:List (Nat×Six Int)):
 D6Direct522Data.lookup j (row.filter (fun z=>p z.1))=D6Direct522Data.lookup j row:=by
 induction row with
 | nil=>rfl
 | cons x xs ih=>
   rcases x with ⟨a,v⟩
   cases h:p a
   · have ne:j≠a:=by intro E;subst a;rw [hj] at h;contradiction
     simp [List.filter,h,D6Direct522Data.lookup,ne,ih]
   · simp [List.filter,h,D6Direct522Data.lookup,ih]
theorem lookup_map_injective (f:Nat→Nat)(hf:∀a b:Nat,f a=f b→a=b)(j:Nat)(row:List (Nat×Six Int)):
 D6Direct522Data.lookup (f j) (row.map (fun z=>(f z.1,z.2)))=D6Direct522Data.lookup j row:=by
 induction row with
 | nil=>rfl
 | cons x xs ih=>
   rcases x with ⟨a,v⟩
   by_cases h:j=a
   · subst a;simp [D6Direct522Data.lookup]
   · have E:f j≠f a:=fun H=>h (hf j a H)
     simp [D6Direct522Data.lookup,h,E,ih]
theorem old_part_transport (r j:Nat)(hr:r<22)(h9:r≠9)(hj:j<45)
 (H:(rows[r]?.getD []).filter (fun z=>keepCol (rowDescriptor[r]?.getD (0,0)).1 z.1)=
   (D6Direct528Data.rows[oldIndex r]?.getD []).map (fun z=>(newCol (rowDescriptor[r]?.getD (0,0)).1 z.1,z.2))):
 rowAt r (newCol (rowDescriptor[r]?.getD (0,0)).1 j)=sourceRow r (newCol (rowDescriptor[r]?.getD (0,0)).1 j):=by
 let g:=(rowDescriptor[r]?.getD (0,0)).1
 have E:=lookup_filter_keep (keepCol g) (newCol g j) (keep_old g ⟨j,hj⟩) (rows[r]?.getD [])
 unfold rowAt
 rw [←E,H,lookup_map_injective (newCol g) (newCol_injective g)]
 change D6Direct528Data.rowAt (oldIndex r) j=_
 rw [D6Direct528OriginalDense.rowAt_source _ _ (by unfold oldIndex;split <;> omega) hj]
 exact (sourceRow_old r j hr h9 hj).symm
theorem hole_or_old (g:Nat)(k:Fin 48):
 (∃j:Fin 45,newCol g j.val=k.val) ∨ (∃j:Fin 3,hole g j.val=k.val):=by
 by_cases h:g=1
 · subst g;revert k;decide +kernel
 · have A:∀j:Nat,newCol g j=newCol 0 j:=by intro j;simp [newCol,h]
   have B:∀j:Nat,hole g j=hole 0 j:=by intro j;simp [hole,h]
   simp only [A,B]
   revert k;decide +kernel
#print axioms lookup_filter_keep
#print axioms lookup_map_injective
#print axioms old_part_transport
#print axioms hole_or_old
end D6Direct529SourceReuseCore