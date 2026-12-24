import D5CayleyUnitNonzero
import D5CayleyActual
namespace D5PadicCubicUnitDelta
open D5CayleyDegree D5CayleyEval D5CayleyActual D5CayleyUnitNonzero D5CayleyFiniteGrid
open Polynomial D5NormCoeffExact D5PadicCubicUnitNorm D5ActualNormDelta
variable {p:ℕ}[Fact p.Prime]
set_option maxHeartbeats 500000

private theorem norm_distribute {R:Type*}[CommRing R](v u f g:R):
    (v*f)*(v*f)+u*v*(g*g)=v*(v*f^2+u*g^2):=by ring

private theorem norm_distribute_sq {R:Type*}[CommRing R](v u f g:R):
    (v*f)^2+u*v*g^2=v*(v*f^2+u*g^2):=by ring

private theorem tri_eq_of {R:Type*}{v w:Tri R}(hr:v.r=w.r)(ha:v.a=w.a)(he:v.e=w.e):v=w:=by
  cases v
  cases w
  simp only [Tri.mk.injEq] at *
  exact ⟨hr,ha,he⟩

/-- Full same-target nonsplit/split beta-unit norm with actual Delta unit:
    no separately supplied Delta witness. The degree-18 residue choice
    is lifted into the same original p-adic cubic norm pair. -/
theorem padic_cubic_unit_delta (d U c Z:ℤ_[p])(V:ℤ_[p]ˣ)
    (hp:18<p)(h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hd:PadicInt.toZMod d≠0)
    (hU:PadicInt.toZMod U≠0)(hc:PadicInt.toZMod c≠0)
    (hB:(PadicInt.toZMod Z)^3-PadicInt.toZMod d≠0):
    ∃ r a e g b s:ℤ_[p],PadicInt.toZMod (e*b-s*a)≠0 ∧
      AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)):=by
  obtain ⟨f,g,hW⟩:=padic_cubic_unit_norm d U c Z V h2 h3 hd hU hc hB
  obtain ⟨f0,f1,f2,hf⟩:=cubic_repr d f
  obtain ⟨g0,g1,g2,hg⟩:=cubic_repr d g
  change AdjoinRoot (cubicP d) at f g
  let R0:Tri ℤ_[p]:=scale (V:ℤ_[p]) ⟨f0,f1,f2⟩
  let S0:Tri ℤ_[p]:=⟨g0,g1,g2⟩
  let A:=AdjoinRoot (cubicP d)
  let of:=AdjoinRoot.of (cubicP d)
  have hF:mkTri d R0=of (V:ℤ_[p])*f:=by
    rw [mk_scale]
    exact congrArg (fun w:A=>of (V:ℤ_[p])*w) hf.symm
  have hG:mkTri d S0=g:=hg.symm
  let β:Tri ℤ_[p]:=⟨c*(V:ℤ_[p])*Z,-(c*(V:ℤ_[p])),0⟩
  have Hβ:mkTri d β=of (c*(V:ℤ_[p]))*(of Z-AdjoinRoot.root (cubicP d)):=by
    simp only [mkTri,β,quad,map_zero,map_neg,_root_.map_mul,_root_.map_add,zero_mul,add_zero,AdjoinRoot.mk_C]
    change of c*of (V:ℤ_[p])*of Z+ -(of c*of (V:ℤ_[p]))*AdjoinRoot.root (cubicP d)=of c*of (V:ℤ_[p])*(of Z-AdjoinRoot.root (cubicP d))
    ring
  have hTri:mkTri d (add (mul d R0 R0) (scale (U*(V:ℤ_[p])) (mul d S0 S0)))=mkTri d β:=by
    rw [mk_add,mk_mul d R0 R0,mk_scale d (U*(V:ℤ_[p])) (mul d S0 S0),mk_mul d S0 S0,hF,hG,Hβ]
    simp only [_root_.map_mul]
    change (of (V:ℤ_[p])*f)*(of (V:ℤ_[p])*f)+of U*of (V:ℤ_[p])*(g*g)=of c*of (V:ℤ_[p])*(of Z-AdjoinRoot.root (cubicP d))
    have HW:of (V:ℤ_[p])*(f:A)^2+of U*(g:A)^2=of c*(of Z-AdjoinRoot.root (cubicP d)):=hW
    calc
      _=of (V:ℤ_[p])*(of (V:ℤ_[p])*f^2+of U*g^2):=norm_distribute (of (V:ℤ_[p])) (of U) f g
      _=of (V:ℤ_[p])*(of c*(of Z-AdjoinRoot.root (cubicP d))):=congrArg (fun z:A=>of (V:ℤ_[p])*z) HW
      _=_:=by ring
  let Q:=add (mul d R0 R0) (scale (U*(V:ℤ_[p])) (mul d S0 S0))
  have hTriEq:Q=β:=by
    obtain ⟨hr,ha,he⟩:=mk_quad_inj d Q.r Q.a Q.e β.r β.a β.e hTri
    exact tri_eq_of hr ha he
  let bar:ℤ_[p]→+*ZMod p:=PadicInt.toZMod
  let rF:=mapTri bar R0
  let sF:=mapTri bar S0
  let AF:=bar U*bar (V:ℤ_[p])
  let cF:=bar c*bar (V:ℤ_[p])
  have hv:bar (V:ℤ_[p])≠0:=isUnit_iff_ne_zero.mp ((Units.isUnit V).map bar)
  have hWf:add (mul (bar d) rF rF) (scale AF (mul (bar d) sF sF))=⟨cF*bar Z,-cF,0⟩:=by
    have H:=congrArg (mapTri bar) hTriEq
    dsimp only [Q,β] at H
    rw [D5CayleyEval.map_add,map_mul_tri bar d R0 R0,map_scale bar (U*(V:ℤ_[p])) (mul d S0 S0),map_mul_tri bar d S0 S0] at H
    simpa only [mapTri,_root_.map_mul,_root_.map_neg,map_zero,rF,sF,AF,cF] using H
  have hNZ:=unit_beta_bad_nonzero (bar d) AF cF (bar Z) rF sF hd
    (mul_ne_zero hU hv) h2 h3 (mul_ne_zero hc hv) hB hWf
  have hcard:18<Fintype.card (ZMod p):=by rw [ZMod.card];exact hp
  obtain ⟨LF,hLF⟩:=actual_good_L (bar d) AF rF sF hcard hNZ
  obtain ⟨l0,hl0⟩:=ZMod.ringHom_surjective bar LF.r
  obtain ⟨l1,hl1⟩:=ZMod.ringHom_surjective bar LF.a
  obtain ⟨l2,hl2⟩:=ZMod.ringHom_surjective bar LF.e
  let L:Tri ℤ_[p]:=⟨l0,l1,l2⟩
  have Hmap:mapTri bar L=LF:=by
    cases LF
    simp [mapTri,L,hl0,hl1,hl2]
  have hBad:bar (bad d (U*(V:ℤ_[p])) R0 S0 L)≠0:=by
    rw [map_bad,_root_.map_mul,Hmap]
    exact hLF
  have hBadU:IsUnit (bad d (U*(V:ℤ_[p])) R0 S0 L):=D5PadicSplitUnits.unit_of_residue_ne_zero _ hBad
  obtain ⟨R1,S1,hD1,hN1⟩:=bad_unit_works d (U*(V:ℤ_[p])) R0 S0 L hBadU
  let iV:=((V⁻¹:ℤ_[p]ˣ):ℤ_[p])
  let F1:=scale iV R1
  have Hdelta:delta F1 S1=iV*delta R1 S1:=by unfold F1 delta scale;ring
  have hDu:IsUnit (delta F1 S1):=by rw [Hdelta];exact (Units.isUnit (V⁻¹)).mul hD1
  have hfR:of (V:ℤ_[p])*mkTri d F1=mkTri d R1:=by
    unfold F1
    rw [mk_scale,←mul_assoc,←_root_.map_mul]
    change of ((V:ℤ_[p])*iV)*_=_
    rw [show (V:ℤ_[p])*iV=1 from Units.mul_inv _,map_one,one_mul]
  refine ⟨F1.r,F1.a,F1.e,S1.r,S1.a,S1.e,isUnit_iff_ne_zero.mp (hDu.map bar),?_⟩
  change of (V:ℤ_[p])*(mkTri d F1)^2+of U*(mkTri d S1)^2=of c*(of Z-AdjoinRoot.root (cubicP d))
  have hVr:IsUnit (of (V:ℤ_[p])):=(Units.isUnit V).map of
  apply hVr.mul_left_cancel
  have HH:of (V:ℤ_[p])*(of (V:ℤ_[p])*(mkTri d F1)^2+of U*(mkTri d S1)^2)=
      (mkTri d R1)^2+of (U*(V:ℤ_[p]))*(mkTri d S1)^2:=by rw [←hfR,_root_.map_mul];ring
  rw [HH,hN1,hF,hG,_root_.map_mul]
  change (of (V:ℤ_[p])*f)^2+of U*of (V:ℤ_[p])*g^2=of (V:ℤ_[p])*(of c*(of Z-AdjoinRoot.root (cubicP d)))
  have HW:of (V:ℤ_[p])*(f:A)^2+of U*(g:A)^2=of c*(of Z-AdjoinRoot.root (cubicP d)):=hW
  calc
    _=of (V:ℤ_[p])*(of (V:ℤ_[p])*f^2+of U*g^2):=norm_distribute_sq (of (V:ℤ_[p])) (of U) f g
    _=_:=congrArg (fun z:A=>of (V:ℤ_[p])*z) HW

#print axioms padic_cubic_unit_delta
end D5PadicCubicUnitDelta
