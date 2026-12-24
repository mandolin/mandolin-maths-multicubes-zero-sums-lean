import D5LocalPhaseFamily
import D5SmallFieldIntegral
namespace D5SmallSameTarget
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws
open D5PhaseReplay D5PhasePolynomial D5PhaseBaseChange D5OuterLocalBridge D5ActualGuard
open D5SmallFieldIntegral D5LocalPhaseFamily D5SameTargetLocal D5PhaseSyncNorms D5ActualCommonScale D5BetaBaseChange

variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]

/-- The same field A is independently specified (global cast);
    comparison A=UV transports all dependent algebra types together. -/
theorem field_phase_integral_A (d A U V c Z X Y:KP)(hA:A=U*V)
    (hd:d≠0)(hU:U≠0)(hV:V≠0)(hc:c≠0)(hZ:Z^3-d≠0)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))
    (wstar:Six d A)(hBase:wstar*star wstar=beta d A (c*V) Z):
    ∃ r a e g b s T H:ZP,
      let W:=mkSix d A (![V*(r:KP),V*(a:KP),V*(e:KP),g,b,s]:Fin 6→KP)
      let L:Q A:=⟨T,H⟩
      let H0:Q A:=QuadraticAlgebra.C (c*V)*⟨V*Y,X⟩
      IsUnit L ∧ ((e:KP)*(b:KP)-(s:KP)*(a:KP))≠0 ∧
      W*star W=(scalar d A L*star (scalar d A L))*beta d A (c*V) Z ∧
      sixNorm d A W=(L*star L)*L*H0:=by
  subst A
  exact field_phase_integral d U V c Z X Y hd hU hV hc hZ hC wstar hBase

/-- Same global rational Hasse seed, same U,V,c,Z,X,Y. Every selected
    small place has a genuine original integer eight-coordinate
    local phase; nonzero finite m,Delta. No new p-adic Hasse witness is
    needed once the one global Hasse seed is given. -/
theorem same_target_any_p (p:PrimePlace)(d U V c Z X Y:ℚ)
    (hd:d≠0)(hU:U≠0)(hV:V≠0)(hc:c≠0)(hZ:Z^3-d≠0)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))
    (w:Tri (U*V))
    (hBase:mkSix d (U*V) (triCoords (U*V) w)*star (mkSix d (U*V) (triCoords (U*V) w))=
      beta d (U*V) (c*V) Z):
    ∃ x:Fin 8→ℤ_[p.val],PhaseAt p d U V c Z X Y x:=by
  let A:ℚ:=U*V
  have hd':(d:LF p)≠0:=by exact_mod_cast hd
  have hU':(U:LF p)≠0:=by exact_mod_cast hU
  have hV':(V:LF p)≠0:=by exact_mod_cast hV
  have hc':(c:LF p)≠0:=by exact_mod_cast hc
  have hZ':(Z:LF p)^3-(d:LF p)≠0:=by exact_mod_cast hZ
  have hC':(V:LF p)*(Y:LF p)^2+(U:LF p)*(X:LF p)^2=(c:LF p)*((Z:LF p)^3-d):=by exact_mod_cast hC
  have hA':(A:LF p)=(U:LF p)*(V:LF p):=Rat.cast_mul U V
  have HB:=local_seed_beta p d A (c*V) Z w hBase
  rw [Rat.cast_mul c V] at HB
  obtain ⟨r,a,e,g,b,s,T,H,hL,hD,hW,hN⟩:=
    field_phase_integral_A (d:LF p) (A:LF p) (U:LF p) (V:LF p) (c:LF p) (Z:LF p) (X:LF p) (Y:LF p)
      hA' hd' hU' hV' hc' hZ' hC' (localSeed p d A w) HB
  let x:Fin 8→ℤ_[p.val]:=![r,a,e,g,b,s,T,H]
  have HE:localEta p A ((QuadraticAlgebra.C (c*V):Q A)*⟨V*Y,X⟩)=
    (QuadraticAlgebra.C ((c*V:ℚ):LF p):Q (A:LF p))*⟨((V*Y:ℚ):LF p),(X:LF p)⟩:=by
    unfold localEta
    rw [map_mul,Qmap_C]
    rfl
  rw [Rat.cast_mul c V,Rat.cast_mul V Y] at HE
  have hWt:localTarget p d A (vAt p U V x)=
      mkSix (d:LF p) (A:LF p) (![ (V:LF p)*(r:LF p),(V:LF p)*(a:LF p),(V:LF p)*(e:LF p),g,b,s]:Fin 6→LF p):=by
    unfold localTarget vAt
    rw [coords_input] <;> rfl
  unfold PhaseAt
  refine ⟨x,hL,?_,?_,?_⟩
  · intro h
    change e*b-s*a=0 at h
    have E:=congrArg (PadicInt.Coe.ringHom (p:=p.val)) h
    simp only [map_sub,map_mul,map_zero] at E
    exact hD E
  · rw [hWt,Rat.cast_mul c V]
    exact hW
  · rw [hWt,HE]
    exact hN

#print axioms same_target_any_p
end D5SmallSameTarget
