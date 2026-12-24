import RR1296D4B2ActualLateCenterPatch
namespace RR1296D4B2ActualFinalDYCenter
open D6FormalActualPorts D6PhysicalProjectionCenters RR1296D4B2ActualLateCenterPatch
lemma actual_centerD_reverse (raw:Fin 364→ℤ)(q:ℕ)(x:Fin 9→PT)(y:Fin 9→ℤ)
 (hc:∀k,((x k).num:ZMod q)=(y k:ZMod q)):
 ∃w:Fin 364→ℤ,(∀k,k.val<241→w k=raw k) ∧ w 241+w 242*(q:ℤ)=1 ∧
 ∀k:Fin 9,(centerD (fun _=>1) w (q:ℤ) k (x k)).1.num=y k:=by
 obtain ⟨w,hp,h1,hx⟩:=actual_late_center_reverse raw 241 (by decide) q x y hc
 exact ⟨w,hp,h1,fun k=>hx k⟩
lemma actual_centerY_reverse (raw:Fin 364→ℤ)(q:ℕ)(x:Fin 9→PT)(y:Fin 9→ℤ)
 (hc:∀k,((x k).num:ZMod q)=(y k:ZMod q)):
 ∃w:Fin 364→ℤ,(∀k,k.val<252→w k=raw k) ∧ w 252+w 253*(q:ℤ)=1 ∧
 ∀k:Fin 9,(centerY (fun _=>1) w (q:ℤ) k (x k)).1.num=y k:=by
 obtain ⟨w,hp,h1,hx⟩:=actual_late_center_reverse raw 252 (by decide) q x y hc
 exact ⟨w,hp,h1,fun k=>hx k⟩
lemma actual_centerZ_reverse (raw:Fin 364→ℤ)(q:ℕ)(x:Fin 9→PT)(y:Fin 9→ℤ)
 (hc:∀k,((x k).num:ZMod q)=(y k:ZMod q)):
 ∃w:Fin 364→ℤ,(∀k,k.val<230→w k=raw k) ∧ w 230+w 231*(q:ℤ)=1 ∧
 ∀k:Fin 9,(centerZ (fun _=>1) w (q:ℤ) k (x k)).1.num=y k:=by
 obtain ⟨w,hp,h1,hx⟩:=actual_late_center_reverse raw 230 (by decide) q x y hc
 exact ⟨w,hp,h1,fun k=>hx k⟩
lemma actual_DY_centers_joint (raw:Fin 364→ℤ)(q:ℕ)(x z:Fin 9→PT)(D Y:Fin 9→ℤ)
 (hD:∀k,((x k).num:ZMod q)=(D k:ZMod q))(hY:∀k,((z k).num:ZMod q)=(Y k:ZMod q)):
 ∃w:Fin 364→ℤ,(∀k,k.val<241→w k=raw k)∧w 241+w 242*(q:ℤ)=1∧w 252+w 253*(q:ℤ)=1∧
 (∀k:Fin 9,(centerD (fun _=>1) w (q:ℤ) k (x k)).1.num=D k) ∧
 ∀k:Fin 9,(centerY (fun _=>1) w (q:ℤ) k (z k)).1.num=Y k:=by
 obtain ⟨v,hv,hv1,hvd⟩:=actual_centerD_reverse raw q x D hD
 obtain ⟨w,hw,hw1,hwy⟩:=actual_centerY_reverse v q z Y hY
 have H241:=hw 241 (by decide)
 have H242:=hw 242 (by decide)
 refine ⟨w,fun k hk=>(hw k (by omega)).trans (hv k hk),by rw [H241,H242];exact hv1,hw1,?_,hwy⟩
 intro k
 unfold centerD
 rw [H241,H242,hw (at241 k) (by unfold at241;simp;omega)]
 exact hvd k
#print axioms actual_DY_centers_joint
#print axioms actual_centerD_reverse
#print axioms actual_centerY_reverse
#print axioms actual_centerZ_reverse
end RR1296D4B2ActualFinalDYCenter

