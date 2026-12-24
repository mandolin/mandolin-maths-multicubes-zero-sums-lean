import D5AtlasRawInitialActual
import D5ActualPadicAvoid
namespace D5AtlasRawGuardGrid
open D5AtlasRawAxes D5AtlasRawInitialActual
variable {R:Type*}[CommRing R]
def scalarGuard (P:Fin 5→R)(c r w:R):R:=
  let A:=Araw c r w
  let d:=polar A P
  let q:=polar P A
  let Q:=secant A P
  let u:=Q 0+Q 1
  let v:=Q 2+Q 3
  let S:=u+v
  let K:=u*(Q 0-Q 1)^2+v*(Q 2-Q 3)^2
  d*q*c*r*u*v*S*K*(Q 1+Q 2)*(S^3+4*Q 4^3)*Q 4
theorem guard_map {T:Type*}[CommRing T](f:R→+*T)(P:Fin 5→R)(c r w:R):
    f (scalarGuard P c r w)=scalarGuard (fun i=>f (P i)) (f c) (f r) (f w):=by
  have EA:=A_map f c r w
  have EQ (i:Fin 5):f (secant (Araw c r w) P i)=secant (Araw (f c) (f r) (f w)) (fun i=>f (P i)) i:=by
    simp only [secant,map_sub,map_mul,polar_map,EA,congrFun EA]
  simp only [scalarGuard,map_mul,map_add,map_sub,map_pow,map_ofNat,polar_map,EA,EQ]
noncomputable def guardPoly (P:Fin 5→R):MvPolynomial (Fin 3) R:=
    scalarGuard (fun i=>MvPolynomial.C (P i)) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
theorem guard_eval (P:Fin 5→R)(c:Fin 3→R):
    MvPolynomial.eval c (guardPoly P)=scalarGuard P (c 0) (c 1) (c 2):=by
  unfold guardPoly
  rw [guard_map (MvPolynomial.eval c)]
  simp
theorem guard_ext_nonzero {T:Type*}[CommRing T][Nontrivial T](f:R→+*T)(P:Fin 5→R)(c:Fin 3→T)
    (H:scalarGuard (fun i=>f (P i)) (c 0) (c 1) (c 2)≠0):guardPoly P≠0:=by
  intro E
  have HH:=guard_map (MvPolynomial.eval₂Hom f c) (fun i=>MvPolynomial.C (P i))
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
  change (MvPolynomial.eval₂Hom f c) (guardPoly P)=_ at HH
  apply H
  rw [E,map_zero] at HH
  simpa using HH.symm
variable {K:Type*}[Field K][CharZero K]
/-- Characteristic-zero polynomial nonzeroness, including the case
    witnessed only over an extension, yields actual integer center
    parameters, even when K=Q_p. No requirement that the square root
    used in a geometric proof already belongs to Q_p. -/
theorem choose_integer_seed (P:Fin 5→K)(hG:guardPoly P≠0):
    ∃ c r w:ℤ,scalarGuard P (c:K) (r:K) (w:K)≠0:=by
  obtain ⟨z,hz⟩:=D5ActualPadicAvoid.integer_grid_nonzero 3 (guardPoly P) hG
    (fun _ x=>(x:K)) (fun _=>Int.cast_injective)
  rw [guard_eval] at hz
  exact ⟨z 0,z 1,z 2,hz⟩
#print axioms guard_map
#print axioms guard_eval
#print axioms guard_ext_nonzero
#print axioms choose_integer_seed
end D5AtlasRawGuardGrid

