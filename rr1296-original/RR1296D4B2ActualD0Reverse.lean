import RR1296D4B2ActualLateInversePatch
import RR1296D4B2ActualLateCenterPatch
namespace RR1296D4B2ActualD0Reverse
open D6FormalActualPorts D6PhysicalActualELiteral RR1296D4B2ActualNeutralWitness RR1296D4B2ActualLateInversePatch RR1296D4B2ActualLateCenterPatch
set_option maxHeartbeats 1000000
lemma actual215_217_D0_reverse (raw:Fin 364→ℤ)(q:ℕ)[Fact q.Prime](G:Fin 10→RR1296D4B2ActualLateCenterPatch.PT)(D:Fin 9→ℤ)
 (hl:((lead215 G).num:ZMod q)≠0)
 (hc:∀k:Fin 9,(D k:ZMod q)*((G 9).num:ZMod q)=((G ⟨k.val,by omega⟩).num:ZMod q)):
 ∃w:Fin 364→ℤ,(∀k,k.val<215→w k=raw k) ∧ w 215*(lead215 G).num+w 216*(q:ℤ)=1 ∧ w 217+w 218*(q:ℤ)=1 ∧
 (∀k:Fin 9,(D0Tape (fun _=>1) w (q:ℤ) G ⟨k.val,by omega⟩).num=D k) ∧ (D0Tape (fun _=>1) w (q:ℤ) G 9).num=1:=by
 obtain ⟨v,hv,hv1⟩:=actual215_inverse_patch raw q G hl
 have Hinv:=neutral_inverse_residue q (lead215 G).num (v 215) (v 216) hv1
 have Hinv':(v 215:ZMod q)*6*((G 9).num:ZMod q)=1:=by simpa [lead215,pMul,pConst,Int.cast_mul,mul_assoc] using Hinv
 have H9:((G 9).num:ZMod q)≠0:=by intro H;rw [H,mul_zero] at Hinv';exact zero_ne_one Hinv'
 let x:Fin 9→RR1296D4B2ActualLateCenterPatch.PT:=fun k=>pMul (G ⟨k.val,by omega⟩) (pMul (pConst 6) (lowerLeadInv (fun _=>1) v (lead215 G)).1)
 have Hx (k:Fin 9):((x k).num:ZMod q)=(D k:ZMod q):=by
  apply mul_right_cancel₀ H9
  rw [hc]
  simp only [x,lowerLeadInv,physInv,pMul,pConst,unitPort,m,one_pow,Finset.prod_const_one,mul_one,one_mul,Int.cast_mul,Int.cast_ofNat]
  linear_combination ((G ⟨k.val,by omega⟩).num:ZMod q)*Hinv'
 obtain ⟨w,hw,h217,hx⟩:=actual_late_center_reverse v 217 (by decide) q x D Hx
 have H215:=hw 215 (by decide)
 have H216:=hw 216 (by decide)
 refine ⟨w,fun k hk=>(hw k (by omega)).trans (hv k hk),by rw [H215,H216];exact hv1,h217,?_,?_⟩
 · intro k
   unfold D0Tape monic9Tape
   simp only [Fin.val_mk,dif_pos k.isLt]
   unfold pair217 lowerD0Center
   have H:(lowerLeadInv (fun _=>1) w (lead215 G)).1=(lowerLeadInv (fun _=>1) v (lead215 G)).1:=by simp [lowerLeadInv,H215,H216]
   rw [H];exact hx k
 · simp [D0Tape,monic9Tape,pConst]
#print axioms actual215_217_D0_reverse
end RR1296D4B2ActualD0Reverse
