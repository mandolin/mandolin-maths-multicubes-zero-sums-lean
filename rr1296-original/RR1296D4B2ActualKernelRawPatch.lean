import RR1296D4B2ActualKernelSeedInteger
import D6Tag1CenteredPhysical
namespace RR1296D4B2ActualKernelRawPatch
open D6FormalActualPorts D6Tag1CenteredPhysical Matrix RR1296D4B2ActualKernelSeedInteger
set_option maxRecDepth 2048

def patchKernel (raw:Fin 364→ℤ)(b:Fin 6→ℤ)(δ:Fin 18⊕Fin 6→ℤ)(k:Fin 364):ℤ:=
 if h:k.val<175 then raw k else if h1:k.val<181 then b ⟨k.val-175,by omega⟩
 else if k.val=181 then 1 else if k.val=182 then 0 else if h2:k.val<207 then
 δ (laneCol ⟨k.val-183,by omega⟩) else raw k
lemma patchKernel_low (raw:Fin 364→ℤ)(b:Fin 6→ℤ)(δ:Fin 18⊕Fin 6→ℤ)(k:Fin 364)(h:k.val<175):patchKernel raw b δ k=raw k:=by simp [patchKernel,h]
lemma patchKernel_b (raw:Fin 364→ℤ)(b:Fin 6→ℤ)(δ:Fin 18⊕Fin 6→ℤ)(j:Fin 6):patchKernel raw b δ (reading175 j)=b j:=by
 unfold patchKernel reading175
 simp only [Fin.val_mk,dif_neg (by omega:¬175+j.val<175),dif_pos (by omega:175+j.val<181)]
 congr 1;apply Fin.ext;simp
lemma patchKernel_181 (raw:Fin 364→ℤ)(b:Fin 6→ℤ)(δ:Fin 18⊕Fin 6→ℤ):patchKernel raw b δ 181=1:=by simp [patchKernel]
lemma patchKernel_182 (raw:Fin 364→ℤ)(b:Fin 6→ℤ)(δ:Fin 18⊕Fin 6→ℤ):patchKernel raw b δ 182=0:=by simp [patchKernel]
lemma patchKernel_delta (raw:Fin 364→ℤ)(b:Fin 6→ℤ)(δ:Fin 18⊕Fin 6→ℤ)(j:Fin 18⊕Fin 6):
 patchKernel raw b δ (reading183 (j.elim cleft cright))=δ j:=by
 let k:Fin 24:=j.elim cleft cright
 have H:laneCol k=j:=by cases j <;> simp [k,laneCol,cleft,cright] <;> congr 1 <;> apply Fin.ext <;> simp <;> omega
 change patchKernel raw b δ (reading183 k)=δ j
 unfold patchKernel reading183
 simp only [Fin.val_mk,dif_neg (by omega:¬183+k.val<175),dif_neg (by omega:¬183+k.val<181),if_neg (by omega:183+k.val≠181),if_neg (by omega:183+k.val≠182),dif_pos (by omega:183+k.val<207)]
 have HH:(⟨183+k.val-183,by omega⟩:Fin 24)=k:=by apply Fin.ext;simp
 rw [HH,H]
#print axioms patchKernel_delta
end RR1296D4B2ActualKernelRawPatch

