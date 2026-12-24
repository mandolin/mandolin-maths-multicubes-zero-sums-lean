import RR1296D4B2ActualStartFourSession
namespace RR1296D4B2ActualStartEarlyGeometry
open D6PhysicalH0Exact D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualProjective D6PhysicalMovingInputs AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6ActualIntegerAllInputs AtlasD6ActualLowerBank RR1296D4B2ActualStartSourceLaws RR1296D4B2ActualLowerBankAllNeutral RR1296D4B2ActualFixedBaseNeutral RR1296D4B2ActualStartPreservation
set_option maxHeartbeats 1400000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
lemma actual_start_early_geometry (p:ℕ)[Fact p.Prime](s:Start ℤ)(hqs:s.q=p)(hs:mapStart φ s=Qstart s.raw)
 (u0 i0:ℤ)(hb:(s.b:ZMod p)≠0)(hu:(u0:ZMod p)*(s.b:ZMod p)=(s.bU:ZMod p))(hi:(i0:ZMod p)*(s.b:ZMod p)=(s.bI:ZMod p))
 (X Y:Fin 4→ℤ)
 (hz:∀j,(((band j:ℤ)*(s.pts.z j).num:ℤ):ZMod p)≠0)
 (hX:∀j,(X j:ZMod p)*(((band j:ℤ)*(s.pts.z j).num:ℤ):ZMod p)=((s.pts.x j).num:ZMod p))
 (hY:∀j,(Y j:ZMod p)*(((band j:ℤ)*(s.pts.z j).num:ℤ):ZMod p)=((s.pts.y j).num:ZMod p))
 (hy1:(Y 1:ZMod p)≠0)(hx2:(X 2:ZMod p)≠0)(hy3p:((Y 3+2:ℤ):ZMod p)≠0)(hy3m:((Y 3-2:ℤ):ZMod p)≠0):
 ∃w:Fin 364→ℤ,(∀k,k.val<137→w k=s.raw k)∧
 let t:Start ℤ:={s with raw:=w}
 mapStart φ t=Qstart w ∧
 t.raw 137*t.b+t.raw 138*t.q=1 ∧ t.raw 139+t.raw 140*t.q=1 ∧
 lower one w t.q (fun j=>(t.pts.x j).num) (fun j=>(t.pts.y j).num) (fun j=>(t.pts.z j).num)=one∧
 (u t one).num=u0 ∧ (ii t one).num=i0 ∧
 ∀j:Fin 4,(projective one w t.q j (t.pts.x j) (t.pts.y j) (t.pts.z j) (t.pts.E j)).1.num=X j ∧
 (projective one w t.q j (t.pts.x j) (t.pts.y j) (t.pts.z j) (t.pts.E j)).2.1.num=Y j:=by
 obtain ⟨w,hp,HF,HL,HU,HI,Hp⟩:=actual_fixed_projective_joint s.raw p s.b s.bU s.bI u0 i0 hb hu hi
   (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num) X Y (fun j=>(s.pts.E j).num)
   hz hX hY hy1 hx2 hy3p hy3m
 have H137:=HF 137
 have H139:=HF 139
 simp [fixedBank] at H137 H139
 obtain ⟨cx,cy,cz,ce⟩:=actual_start_points_const s hs
 refine ⟨w,hp,Start_update_prefix137 s w hs hp,?_,?_,?_,?_,?_,?_⟩
 · rw [hqs];exact H137
 · rw [hqs];exact H139
 · rw [hqs];exact funext HL
 · change (actual_u_from_lower one w s.q s.b s.bU).num=u0;rw [hqs];exact HU
 · change (actual_i_from_lower one w s.q s.b s.bI).num=i0;rw [hqs];exact HI
 · intro j;dsimp only
   rw [hqs,cx j,cy j,cz j,ce j];exact Hp j
#print axioms actual_start_early_geometry
end RR1296D4B2ActualStartEarlyGeometry
