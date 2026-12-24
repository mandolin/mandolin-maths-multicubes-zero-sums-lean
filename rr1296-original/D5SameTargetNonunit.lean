import D5SameTargetLocal
import D5PadicFullVPhase
import D5PadicD2FullPhase
namespace D5SameTargetNonunit
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws
open D5PhasePolynomial D5PhaseReplay D5PhaseBaseChange D5OuterLocalBridge D5OuterLocalUUnits
open D5ActualGuard D5PhaseSyncNorms D5ActualCommonScale D5SameTargetLocal
open D5ResidueCubic D5ActualNormLift D5NormCoeffExact D5NormDivisibility

/-- Any original §4 phase witness on the exact same rational center
    data gives the same global A,C0,H0 target, without unit restrictions
    on U or V at this transfer step. -/
theorem common_witness_outer (p:PrimePlace)(d U V c Z X Y:ℚ)
    (q:CommonUV p d U V c Z X Y)(r a e g b s T H m:ℤ_[p.val])
    (h:PhaseWitness q.d0 q.U0 q.V0 q.c0 q.Z0 q.X0 q.Y0 r a e g b s T H m):
    let A:ℚ:=U*V
    let vt:=inputTri (A:LF p) (![ (V:LF p)*(r:LF p),(V:LF p)*(a:LF p),(V:LF p)*(e:LF p),g,b,s]:Fin 6→LF p)
    let L:Q (A:LF p):=⟨T,H⟩
    let W:=localTarget p d A vt
    let H0:=localEta p A ((QuadraticAlgebra.C (c*V):Q A)*⟨V*Y,X⟩)
    IsUnit L ∧ PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e*b-s*a)≠0 ∧
    W*star W=(scalar (d:LF p) (A:LF p) L*star (scalar (d:LF p) (A:LF p) L))*
      beta (d:LF p) (A:LF p) ((c*V:ℚ):LF p) (Z:LF p) ∧
    sixNorm (d:LF p) (A:LF p) W=(L*star L)*L*H0:=by
  obtain ⟨hL,hm,hDelta,hW,hN⟩:=integral_phase_outer q.d0 q.U0 q.V0 q.c0 q.Z0 q.X0 q.Y0 r a e g b s T H m h
  let A:ℚ:=U*V
  have hAf:(A:LF p)=(q.U0:LF p)*(q.V0:LF p):=by
    rw [q.U_eq,q.V_eq];exact Rat.cast_mul U V
  have hCf:((c*V:ℚ):LF p)=(q.c0:LF p)*(q.V0:LF p):=by
    rw [q.c_eq,q.V_eq];exact Rat.cast_mul c V
  have hYf:((V*Y:ℚ):LF p)=(q.V0:LF p)*(q.Y0:LF p):=by
    rw [q.V_eq,q.Y_eq];exact Rat.cast_mul V Y
  have Hpack:=pack_field_phase (d:LF p) (A:LF p) ((c*V:ℚ):LF p) (Z:LF p) ((V*Y:ℚ):LF p) (X:LF p)
    (q.d0:LF p) (q.U0:LF p) (q.V0:LF p) (q.c0:LF p) (q.Z0:LF p) (q.X0:LF p) (q.Y0:LF p)
    (r:LF p) (a:LF p) (e:LF p) (g:LF p) (b:LF p) (s:LF p) (T:LF p) (H:LF p)
    q.d_eq.symm hAf hCf q.Z_eq.symm hYf q.X_eq.symm hL hW hN
  have HE:localEta p A ((QuadraticAlgebra.C (c*V):Q A)*⟨V*Y,X⟩)=
    (QuadraticAlgebra.C ((c*V:ℚ):LF p):Q (A:LF p))*⟨((V*Y:ℚ):LF p),(X:LF p)⟩:=by
    unfold localEta
    rw [map_mul,Qmap_C]
    rfl
  obtain ⟨hu,hW',hN'⟩:=Hpack
  rw [q.V_eq] at hW' hN'
  rw [←HE] at hN'
  exact ⟨hu,hm,hDelta,hW',hN'⟩

/-- At a selected p|U, the original exact d equation with V a unit
    forces d a unit (no extra d-residue hypothesis). Also p|V symmetric. -/
theorem d_unit_U (p:PrimePlace)(d U V:ℤ_[p.val])
    (hd:4*d= -(U^3+V^3))(hU:PadicInt.toZMod U=0)(hV:PadicInt.toZMod V≠0):
    PadicInt.toZMod d≠0:=by
  intro hz
  have E:=congrArg PadicInt.toZMod hd
  simp only [map_add,map_mul,map_neg,map_pow,map_ofNat,hU,hz,zero_pow (by decide:3≠0),zero_add,mul_zero,zero_eq_neg] at E
  exact (pow_ne_zero 3 hV) E

/-- p|U source norm construction with the exact prescribed factor
    square test on the SAME rational data. This records the original
    nonunit branch, not a substitute UV-unit witness. -/
theorem common_U_nonunit_witness (p:PrimePlace)(d U V c Z X Y:ℚ)
    (q:CommonUV p d U V c Z X Y)
    (hD:4*d= -(U^3+V^3))(hC:V*Y^2+U*X^2=c*(Z^3-d))
    (h2:(2:ZMod p.val)≠0)(h3:(3:ZMod p.val)≠0)
    (hU:PadicInt.toZMod q.U0=0)(hV:PadicInt.toZMod q.V0≠0)(hc:PadicInt.toZMod q.c0≠0)
    (hf:∀ f:Polynomial (ZMod p.val),Irreducible f→f.Monic→f∣cub (PadicInt.toZMod q.d0)→
      ∃ r:AdjoinRoot f,IsUnit r ∧ r^2=AdjoinRoot.mk f ((normPoly q.c0 q.Z0 ((D5PadicSplitUnits.unit_of_residue_ne_zero _ hV).unit)).map PadicInt.toZMod)):
    ∃ r a e g b s T H m:ℤ_[p.val],
      PhaseWitness q.d0 q.U0 q.V0 q.c0 q.Z0 q.X0 q.Y0 r a e g b s T H m:=by
  obtain ⟨hD0,hC0⟩:=common_integral_eq p d U V c Z X Y q hD hC
  let Vu:ℤ_[p.val]ˣ:=(D5PadicSplitUnits.unit_of_residue_ne_zero _ hV).unit
  have hv:(Vu:ℤ_[p.val])=q.V0:=(D5PadicSplitUnits.unit_of_residue_ne_zero _ hV).unit_spec
  have hu:q.U0∈IsLocalRing.maximalIdeal ℤ_[p.val]:=by rw [←PadicInt.ker_toZMod,RingHom.mem_ker];exact hU
  have hd0:=d_unit_U p q.d0 q.U0 q.V0 hD0 hU hV
  have HC:(Vu:ℤ_[p.val])*q.Y0^2+q.U0*q.X0^2=q.c0*(q.Z0^3-q.d0):=by rw [hv];exact hC0
  have HF:∀ f:Polynomial (ZMod p.val),Irreducible f→f.Monic→f∣cub (PadicInt.toZMod q.d0)→
      ∃ r:AdjoinRoot f,IsUnit r ∧ r^2=AdjoinRoot.mk f ((normPoly q.c0 q.Z0 Vu).map PadicInt.toZMod):=by
    exact hf
  obtain ⟨r,a,e,t,h,sigma,hs,hh⟩:=
    D5PadicFullUPhase.padic_U_full_phase q.d0 q.U0 q.c0 q.Z0 q.X0 q.Y0 Vu hu h2 h3 hd0 hc HC HF
  dsimp only at hh
  rw [hv] at hh
  let T:=1+sigma*t
  let H:=-sigma*h
  let m:=T^2+q.U0*q.V0*H^2
  refine ⟨sigma*(T*r),sigma*(T*a-q.U0*H),sigma*(T*e),sigma*(q.V0*H*r),
    sigma*(T+q.V0*H*a),sigma*(q.V0*H*e),T,H,m,?_⟩
  exact ⟨rfl,hh⟩

/-- The symmetric p|V case retains original order, sign, H and
    original U,V. -/
theorem common_V_nonunit_witness (p:PrimePlace)(d U V c Z X Y:ℚ)
    (q:CommonUV p d U V c Z X Y)
    (hD:4*d= -(U^3+V^3))(hC:V*Y^2+U*X^2=c*(Z^3-d))
    (h2:(2:ZMod p.val)≠0)(h3:(3:ZMod p.val)≠0)
    (hV:PadicInt.toZMod q.V0=0)(hU:PadicInt.toZMod q.U0≠0)(hc:PadicInt.toZMod q.c0≠0)
    (hf:∀ f:Polynomial (ZMod p.val),Irreducible f→f.Monic→f∣cub (PadicInt.toZMod q.d0)→
      ∃ r:AdjoinRoot f,IsUnit r ∧ r^2=AdjoinRoot.mk f ((normPoly q.c0 q.Z0 ((D5PadicSplitUnits.unit_of_residue_ne_zero _ hU).unit)).map PadicInt.toZMod)):
    ∃ r a e g b s T H m:ℤ_[p.val],
      PhaseWitness q.d0 q.U0 q.V0 q.c0 q.Z0 q.X0 q.Y0 r a e g b s T H m:=by
  obtain ⟨hD0,hC0⟩:=common_integral_eq p d U V c Z X Y q hD hC
  let Uu:ℤ_[p.val]ˣ:=(D5PadicSplitUnits.unit_of_residue_ne_zero _ hU).unit
  have hu:(Uu:ℤ_[p.val])=q.U0:=(D5PadicSplitUnits.unit_of_residue_ne_zero _ hU).unit_spec
  have hv:q.V0∈IsLocalRing.maximalIdeal ℤ_[p.val]:=by rw [←PadicInt.ker_toZMod,RingHom.mem_ker];exact hV
  have hd0:=d_unit_U p q.d0 q.V0 q.U0 (by rw [add_comm];exact hD0) hV hU
  have HC:q.V0*q.Y0^2+(Uu:ℤ_[p.val])*q.X0^2=q.c0*(q.Z0^3-q.d0):=by rw [hu];exact hC0
  have HF:∀ f:Polynomial (ZMod p.val),Irreducible f→f.Monic→f∣cub (PadicInt.toZMod q.d0)→
      ∃ r:AdjoinRoot f,IsUnit r ∧ r^2=AdjoinRoot.mk f ((normPoly q.c0 q.Z0 Uu).map PadicInt.toZMod):=by
    exact hf
  obtain ⟨r,a,e,g,b,s,T,H,m,hh⟩:=
    D5PadicFullVPhase.padic_V_full_phase q.d0 q.V0 q.c0 q.Z0 q.X0 q.Y0 Uu hv h2 h3 hd0 hc HC HF
  rw [hu] at hh
  exact ⟨r,a,e,g,b,s,T,H,m,hh⟩

#print axioms common_witness_outer
#print axioms common_U_nonunit_witness
#print axioms common_V_nonunit_witness
end D5SameTargetNonunit
