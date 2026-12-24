import D6SourceWidenCore
import D6Direct535Source
import D6Direct529Source
namespace D6SourceWidenExisting
open D6SourceWidenCore RR1296OriginalLabelExtract RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem newCol16_old (g j:Nat):newCol 16 g j=D6Direct529Source.newCol g j:=by rfl
theorem fast535_0 (j:Fin 48):fast 17 0 j.val=D6Direct535Source.fastColumn 0 j.val:=by
 revert j;decide +kernel
theorem fast535_1 (j:Fin 48):fast 17 1 j.val=D6Direct535Source.fastColumn 1 j.val:=by
 revert j;decide +kernel
theorem fast535 (g j:Nat)(hj:j<48):fast 17 g j=D6Direct535Source.fastColumn g j:=by
 by_cases h:g=1
 · subst g;exact fast535_1 ⟨j,hj⟩
 · have A:fast 17 g j=fast 17 0 j:=by simp [fast,h]
   have B:D6Direct535Source.fastColumn g j=D6Direct535Source.fastColumn 0 j:=by simp [D6Direct535Source.fastColumn,h]
   rw [A,B];exact fast535_0 ⟨j,hj⟩
theorem fast536_0 (j:Fin 51):fast 18 0 j.val=masterIndex 536 0 j.val:=by
 revert j;decide +kernel
theorem fast536_1 (j:Fin 51):fast 18 1 j.val=masterIndex 536 1 j.val:=by
 revert j;decide +kernel
theorem fast536 (g j:Nat)(hj:j<51):fast 18 g j=masterIndex 536 g j:=by
 by_cases h:g=1
 · subst g;exact fast536_1 ⟨j,hj⟩
 · have A:fast 18 g j=fast 18 0 j:=by simp [fast,h]
   have B:masterIndex 536 g j=masterIndex 536 0 j:=by unfold masterIndex adjustedMonomial;simp [h]
   rw [A,B];exact fast536_0 ⟨j,hj⟩
theorem actual_masterIndex536 (g j:Nat)(hj:j<48):
 masterIndex 536 g (newCol 17 g j)=D6Direct535Source.fastColumn g j:=by
 have H:newCol 17 g j<51:=newCol_lt 17 g j (by omega)
 rw [←fast536 g _ H]
 rw [fast_widen 17 g j (by decide) (by decide)]
 exact fast535 g j hj
#print axioms newCol16_old
#print axioms fast535_0
#print axioms fast535_1
#print axioms fast536_0
#print axioms fast536_1
#print axioms actual_masterIndex536
end D6SourceWidenExisting