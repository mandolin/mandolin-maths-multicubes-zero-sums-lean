import RR1296D4B2ActualRawLowerUpperEval
namespace RR1296D4B2ActualRawLastSlot
open AtlasEmbed AtlasRaw137 RR1296D4B2ActualRawWitnessCompleteStart RR1296D4B2ActualRaw137FourBlocks

def lastSlot (v:Fin 137→ℤ)(l:ℤ):Fin 137→ℤ:=fun k=>if k=136 then l else v k
lemma lastSlot_other (v:Fin 137→ℤ)(l:ℤ)(k:Fin 137)(h:k.val<136):lastSlot v l k=v k := by
 unfold lastSlot
 rw [if_neg];intro H;subst k;norm_num at h
lemma lastSlot_last (v:Fin 137→ℤ)(l:ℤ):lastSlot v l 136=l := by simp [lastSlot]
lemma lastSlot_x (v:Fin 137→ℤ)(l:ℤ):newX (lastSlot v l)=newX v:=by funext i;apply lastSlot_other;change i.val<136;omega
lemma lastSlot_phi (v:Fin 137→ℤ)(l:ℤ):newPhi (lastSlot v l)=newPhi v:=by funext i;apply lastSlot_other;change 6+i.val<136;omega
lemma lastSlot_a (v:Fin 137→ℤ)(l:ℤ):newA (lastSlot v l)=newA v:=by funext j i;apply lastSlot_other;change 40+6*j.val+i.val<136;omega
lemma lastSlot_block (v:Fin 137→ℤ)(l:ℤ)(j:Fin 4)(i:Fin 7):lastSlot v l (blockIdx j i)=v (blockIdx j i):=by apply lastSlot_other;change 12+7*j.val+i.val<136;omega
lemma lastSlot_t (v:Fin 137→ℤ)(l:ℤ):tInput (lastSlot v l)=tInput v:=by funext j;exact lastSlot_block v l j 0
lemma lastSlot_blockInt (v:Fin 137→ℤ)(l:ℤ)(j:Fin 4)(i:Fin 7):blockInt (lastSlot v l) j i=blockInt v j i:=by simp [blockInt,lastSlot_block]
lemma lastSlot_r (v:Fin 137→ℤ)(l:ℤ):rInt (lastSlot v l)=rInt v:=by simp [rInt,lastSlot_x]
lemma lastSlot_gamma (v:Fin 137→ℤ)(l:ℤ):gammaInt (lastSlot v l)=gammaInt v:=by simp [gammaInt,barInt,lastSlot_x,lastSlot_phi]
lemma lastSlot_e1 (v:Fin 137→ℤ)(l:ℤ):e1Int (lastSlot v l)=e1Int v:=by simp [e1Int,cFactorInt,lastSlot_blockInt,lastSlot_r]
lemma lastSlot_dev (v:Fin 137→ℤ)(l:ℤ):devInt (lastSlot v l)=devInt v:=by funext i;simp [devInt,lastSlot_a,lastSlot_t]
lemma lastSlot_rho (v:Fin 137→ℤ)(l:ℤ):rhoInt (lastSlot v l)=rhoInt v:=by simp [rhoInt,barInt,zInt,devInt,lastSlot_x,lastSlot_phi,lastSlot_e1,lastSlot_dev]
lemma lastSlot_rawBlock (v:Fin 137→ℤ)(l:ℤ)(j:Fin 4)(i:Fin 7):rawBlock (lastSlot v l) j i=rawBlock v j i:=lastSlot_block v l j i
lemma lastSlot_rawC (v:Fin 137→ℤ)(l:ℤ)(j:Fin 4):actualRawC (rInt (lastSlot v l)) (lastSlot v l) j=actualRawC (rInt v) v j:=by simp [actualRawC,actualRawDelta,lastSlot_r,lastSlot_rawBlock]
lemma lastSlot_rawD (v:Fin 137→ℤ)(l:ℤ)(j:Fin 4):actualRawD1 (rInt (lastSlot v l)) (lastSlot v l) j=actualRawD1 (rInt v) v j:=by simp [actualRawD1,actualRawDelta,lastSlot_r,lastSlot_rawBlock]
lemma lastSlot_center (v:Fin 137→ℤ)(l:ℤ)(h:rhoInt v=rInt v*l):rhoInt (lastSlot v l)=rInt (lastSlot v l)*(lastSlot v l 136):=by rw [lastSlot_rho,lastSlot_r,lastSlot_last,h]
#print axioms lastSlot_center
#print axioms lastSlot_rawC
#print axioms lastSlot_rawD
end RR1296D4B2ActualRawLastSlot

