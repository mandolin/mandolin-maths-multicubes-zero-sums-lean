import RR1296D4B2ActualNeutralWitness
import D6CleanActualLowerBank
set_option maxRecDepth 2048
namespace RR1296D4B2ActualProjectiveRawPatch
open Matrix D6Tag1ActualProjective D6FormalActualPorts AtlasD6ActualLowerBank AtlasD6ActualEarlyRoots

def patchProject (raw:Fin 364→ℤ)(B:Fin 4→Fin 6→ℤ)(L:Fin 8→ℤ)(k:Fin 364):ℤ:=
 if h:k.val<143 then raw k else if h1:k.val<167 then B ⟨(k.val-143)/6,by omega⟩ ⟨(k.val-143)%6,by omega⟩
 else if h2:k.val<175 then L ⟨k.val-167,by omega⟩ else raw k
lemma patchProject_low (raw:Fin 364→ℤ)(B:Fin 4→Fin 6→ℤ)(L:Fin 8→ℤ)(k:Fin 364)(hk:k.val<143):patchProject raw B L k=raw k:=by simp [patchProject,hk]
lemma patchProject_block (raw:Fin 364→ℤ)(B:Fin 4→Fin 6→ℤ)(L:Fin 8→ℤ)(j:Fin 4)(i:Fin 6):patchProject raw B L ⟨143+6*j.val+i.val,by omega⟩=B j i:=by
 unfold patchProject
 simp only [Fin.val_mk,dif_neg (by omega:¬143+6*j.val+i.val<143),dif_pos (by omega:143+6*j.val+i.val<167)]
 congr 1 <;> apply Fin.ext <;> simp only [Fin.val_mk] <;> omega
lemma patchProject_late (raw:Fin 364→ℤ)(B:Fin 4→Fin 6→ℤ)(L:Fin 8→ℤ)(i:Fin 8):patchProject raw B L ⟨167+i.val,by omega⟩=L i:=by
 unfold patchProject
 simp only [Fin.val_mk,dif_neg (by omega:¬167+i.val<143),dif_neg (by omega:¬167+i.val<167),dif_pos (by omega:167+i.val<175)]
 congr 1;apply Fin.ext;simp
lemma patchProject_reads (raw:Fin 364→ℤ)(B:Fin 4→Fin 6→ℤ)(L:Fin 8→ℤ)(j:Fin 4):
 let w:=patchProject raw B L
 w (iRead j)=B j 0 ∧ w (iNext j)=B j 1 ∧ w (cRead j)=B j 2 ∧ w (cNext j)=B j 3 ∧ w (rxRead j)=B j 4 ∧ w (ryRead j)=B j 5:=by
 dsimp only
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · exact patchProject_block raw B L j 0
 · rw [show iNext j=⟨143+6*j.val+(1:Fin 6).val,by omega⟩ from Fin.ext (by unfold iNext;simp;omega)];exact patchProject_block raw B L j 1
 · rw [show cRead j=⟨143+6*j.val+(2:Fin 6).val,by omega⟩ from Fin.ext (by unfold cRead;simp;omega)];exact patchProject_block raw B L j 2
 · rw [show cNext j=⟨143+6*j.val+(3:Fin 6).val,by omega⟩ from Fin.ext (by unfold cNext;simp;omega)];exact patchProject_block raw B L j 3
 · rw [show rxRead j=⟨143+6*j.val+(4:Fin 6).val,by omega⟩ from Fin.ext (by unfold rxRead;simp;omega)];exact patchProject_block raw B L j 4
 · rw [show ryRead j=⟨143+6*j.val+(5:Fin 6).val,by omega⟩ from Fin.ext (by unfold ryRead;simp;omega)];exact patchProject_block raw B L j 5
#print axioms patchProject_reads
end RR1296D4B2ActualProjectiveRawPatch


