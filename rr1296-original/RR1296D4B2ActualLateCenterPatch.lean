import RR1296D4B2ActualNeutralWitness
import D6PhysicalProjectionCenters
namespace RR1296D4B2ActualLateCenterPatch
open D6FormalActualPorts RR1296D4B2ActualNeutralWitness
abbrev PT:=Port (Fin 364) ℤ

def patchCenter (raw:Fin 364→ℤ)(r:ℕ)(δ:Fin 9→ℤ)(k:Fin 364):ℤ:=
 if h:k.val=r then 1 else if h:k.val=r+1 then 0 else if h:k.val≥r+2 ∧ k.val<r+11 then δ ⟨k.val-(r+2),by omega⟩ else raw k
lemma patch_center_low (raw:Fin 364→ℤ)(r:ℕ)(δ:Fin 9→ℤ)(k:Fin 364)(h:k.val<r):patchCenter raw r δ k=raw k:=by
 simp [patchCenter,show k.val≠r by omega,show k.val≠r+1 by omega,show ¬(k.val≥r+2 ∧ k.val<r+11) by omega]
lemma patch_center_eta (raw:Fin 364→ℤ)(r:ℕ)(hr:r+11≤364)(δ:Fin 9→ℤ):patchCenter raw r δ ⟨r,by omega⟩=1:=by simp [patchCenter]
lemma patch_center_xi (raw:Fin 364→ℤ)(r:ℕ)(hr:r+11≤364)(δ:Fin 9→ℤ):patchCenter raw r δ ⟨r+1,by omega⟩=0:=by simp [patchCenter,show r+1≠r by omega]
lemma patch_center_shift (raw:Fin 364→ℤ)(r:ℕ)(hr:r+11≤364)(δ:Fin 9→ℤ)(k:Fin 9):patchCenter raw r δ ⟨r+2+k.val,by omega⟩=δ k:=by
 unfold patchCenter
 simp only [Fin.val_mk,dif_neg (by omega: r+2+k.val≠r),dif_neg (by omega:r+2+k.val≠r+1),dif_pos (by omega:r+2+k.val≥r+2 ∧ r+2+k.val<r+11)]
 congr 1;apply Fin.ext;simp
lemma actual_late_center_reverse (raw:Fin 364→ℤ)(r:ℕ)(hr:r+11≤364)(q:ℕ)(x:Fin 9→PT)(y:Fin 9→ℤ)
 (hc:∀k:Fin 9,((x k).num:ZMod q)=(y k:ZMod q)):
 ∃w:Fin 364→ℤ,(∀k,k.val<r→w k=raw k)∧w ⟨r,by omega⟩+w ⟨r+1,by omega⟩*(q:ℤ)=1 ∧
 ∀k:Fin 9,(physCenter (fun _=>1) ⟨r,by omega⟩ (x k) (q:ℤ) (w ⟨r,by omega⟩) (w ⟨r+1,by omega⟩) (w ⟨r+2+k.val,by omega⟩)).1.num=y k:=by
 classical
 choose δ hd using fun k=>neutral_center q (x k).num (y k) (hc k)
 let w:=patchCenter raw r δ
 refine ⟨w,fun k hk=>patch_center_low raw r δ k hk,?_,?_⟩
 · change patchCenter raw r δ _+patchCenter raw r δ _*(q:ℤ)=1
   rw [patch_center_eta raw r hr δ,patch_center_xi raw r hr δ,zero_mul,add_zero]
 · intro k
   change (physCenter (fun _=>1) _ (x k) (q:ℤ) (patchCenter raw r δ _) (patchCenter raw r δ _) (patchCenter raw r δ _)).1.num=y k
   rw [patch_center_eta raw r hr δ,patch_center_xi raw r hr δ,patch_center_shift raw r hr δ k]
   simpa [physCenter,pMul,pAdd,pConst,unitPort,flat,m] using hd k
#print axioms actual_late_center_reverse
end RR1296D4B2ActualLateCenterPatch

