import D5BetaBaseChange
namespace D5SameTargetLocal
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5PhasePolynomial
open D5PhaseReplay D5PhaseBaseChange D5OuterLocalBridge D5OuterLocalUUnits D5ActualGuard
open D5PhaseSyncNorms D5ActualCommonScale D5BetaBaseChange
variable {K:Type*}[Field K]

theorem coords_input (A:K)(x:Fin 6→K):triCoords A (inputTri A x)=x:=by
  funext i
  fin_cases i <;> rfl

/-- The representation of the integral local witness in the common
    global A,d slots is exact, including original coordinates. The
    equalities are field equalities; dependent types transport together. -/
theorem pack_field_phase
    (D A C0 Z0 Y0 X0 d U V c Z X Y r a e g b s T H:K)
    (hD:D=d)(hA:A=U*V)(hC:C0=c*V)(hZ:Z0=Z)(hY:Y0=V*Y)(hX:X0=X)
    (hL:IsUnit (lambda U V T H))
    (hW:localW d U V r a e g b s*star (localW d U V r a e g b s)=
      (scalar d (U*V) (lambda U V T H)*star (scalar d (U*V) (lambda U V T H)))*beta d (U*V) (c*V) Z)
    (hN:sixNorm d (U*V) (localW d U V r a e g b s)=
      (lambda U V T H*star (lambda U V T H))*lambda U V T H*
        ((QuadraticAlgebra.C (c*V):Q (U*V))*⟨V*Y,X⟩)):
    let vt:=inputTri A (![V*r,V*a,V*e,g,b,s]:Fin 6→K)
    let L:Q A:=⟨T,H⟩
    let W:=mkSix D A (triCoords A vt)
    IsUnit L ∧ W*star W=(scalar D A L*star (scalar D A L))*beta D A C0 Z0 ∧
      sixNorm D A W=(L*star L)*L*((QuadraticAlgebra.C C0:Q A)*⟨Y0,X0⟩):=by
  subst D A C0 Z0 Y0 X0
  simp only [coords_input]
  exact ⟨hL,hW,hN⟩

/-- Integral lift of the SAME global normalized data to one prime
    place. No alternative local center is hidden in this structure. -/
structure CommonUV (p:PrimePlace)(d U V c Z X Y:ℚ) where
  d0 : ℤ_[p.val]
  U0 : ℤ_[p.val]
  V0 : ℤ_[p.val]
  c0 : ℤ_[p.val]
  Z0 : ℤ_[p.val]
  X0 : ℤ_[p.val]
  Y0 : ℤ_[p.val]
  d_eq : (d0:LF p)=(d:LF p)
  U_eq : (U0:LF p)=(U:LF p)
  V_eq : (V0:LF p)=(V:LF p)
  c_eq : (c0:LF p)=(c:LF p)
  Z_eq : (Z0:LF p)=(Z:LF p)
  X_eq : (X0:LF p)=(X:LF p)
  Y_eq : (Y0:LF p)=(Y:LF p)

/-- The two original integral equations are derived from common
    rational equations and actual embedding, not independently assumed. -/
theorem common_integral_eq (p:PrimePlace)(d U V c Z X Y:ℚ)
    (q:CommonUV p d U V c Z X Y)
    (hD:4*d= -(U^3+V^3))(hC:V*Y^2+U*X^2=c*(Z^3-d)):
    4*q.d0= -(q.U0^3+q.V0^3) ∧ q.V0*q.Y0^2+q.U0*q.X0^2=q.c0*(q.Z0^3-q.d0):=by
  let f:ℤ_[p.val]→+*LF p:=PadicInt.Coe.ringHom
  constructor
  · apply Subtype.coe_injective
    change f (4*q.d0)=f (-(q.U0^3+q.V0^3))
    simp only [map_mul,map_pow,map_add,map_neg,map_ofNat]
    change (4:LF p)*(q.d0:LF p)= -((q.U0:LF p)^3+(q.V0:LF p)^3)
    rw [q.d_eq,q.U_eq,q.V_eq]
    exact_mod_cast hD
  · apply Subtype.coe_injective
    change f (q.V0*q.Y0^2+q.U0*q.X0^2)=f (q.c0*(q.Z0^3-q.d0))
    simp only [map_mul,map_pow,map_add,map_sub]
    change (q.V0:LF p)*(q.Y0:LF p)^2+(q.U0:LF p)*(q.X0:LF p)^2=(q.c0:LF p)*((q.Z0:LF p)^3-(q.d0:LF p))
    rw [q.V_eq,q.Y_eq,q.U_eq,q.X_eq,q.c_eq,q.Z_eq,q.d_eq]
    exact_mod_cast hC

/-- Same-global-target §4 local unit branch with all actual coefficients
    retained. Returns the original §4 r,a,e,g,b,s,T,H,m and exact
    outer phase conditions, including original m and Delta guards. -/
theorem local_UV_same_target (p:PrimePlace)(d U V c Z X Y:ℚ)
    (q:CommonUV p d U V c Z X Y)(hp:18<p.val)
    (h2:(2:ZMod p.val)≠0)(h3:(3:ZMod p.val)≠0)
    (hU:PadicInt.toZMod q.U0≠0)(hV:PadicInt.toZMod q.V0≠0)(hc:PadicInt.toZMod q.c0≠0)
    (hNot:¬(PadicInt.toZMod q.X0=0∧PadicInt.toZMod q.Y0=0∧PadicInt.toZMod q.Z0=0))
    (hD:4*d= -(U^3+V^3))(hC:V*Y^2+U*X^2=c*(Z^3-d)):
    ∃ r a e g b s T H m:ℤ_[p.val],
      let A:ℚ:=U*V
      let vt:=inputTri (A:LF p) (![ (V:LF p)*(r:LF p),(V:LF p)*(a:LF p),(V:LF p)*(e:LF p),g,b,s]:Fin 6→LF p)
      let L:Q (A:LF p):=⟨T,H⟩
      let W:=localTarget p d A vt
      let H0:=localEta p A ((QuadraticAlgebra.C (c*V):Q A)*⟨V*Y,X⟩)
      IsUnit L ∧ PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e*b-s*a)≠0 ∧
      W*star W=(scalar (d:LF p) (A:LF p) L*star (scalar (d:LF p) (A:LF p) L))*
        beta (d:LF p) (A:LF p) ((c*V:ℚ):LF p) (Z:LF p) ∧
      sixNorm (d:LF p) (A:LF p) W=(L*star L)*L*H0:=by
  obtain ⟨hD0,hC0⟩:=common_integral_eq p d U V c Z X Y q hD hC
  let Vu:ℤ_[p.val]ˣ:=(D5PadicSplitUnits.unit_of_residue_ne_zero _ hV).unit
  have hv:(Vu:ℤ_[p.val])=q.V0:=(D5PadicSplitUnits.unit_of_residue_ne_zero _ hV).unit_spec
  have HD:4*q.d0= -(q.U0^3+(Vu:ℤ_[p.val])^3):=by rw [hv];exact hD0
  have HC:(Vu:ℤ_[p.val])*q.Y0^2+q.U0*q.X0^2=q.c0*(q.Z0^3-q.d0):=by rw [hv];exact hC0
  obtain ⟨r,a,e,g,b,s,T,H,m,hL,hm,hDelta,hW,hN⟩:=
    padic_UV_outer q.d0 q.U0 q.c0 q.Z0 q.X0 q.Y0 Vu hp h2 h3 hU hc HD hNot HC
  rw [hv] at hL hW hN
  let F:=LF p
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
  exact ⟨r,a,e,g,b,s,T,H,m,hu,hm,hDelta,hW',hN'⟩

#print axioms common_integral_eq
#print axioms pack_field_phase
#print axioms local_UV_same_target
end D5SameTargetLocal
