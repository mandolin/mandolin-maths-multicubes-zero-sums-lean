import D5OuterLocalUUnits
namespace D5BetaBaseChange
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5NormCoeffExact
open D5PhasePolynomial D5PhaseReplay D5PhaseBaseChange D5OuterLocalBridge D5ActualGuard
open D5PhaseSyncNorms D5ActualCommonScale
variable {K L:Type*}[Field K][Field L]

def betaCoords (C0 Z:K):Fin 6→K:=![C0*Z,-C0,0,0,0,0]

theorem beta_repr (d A C0 Z:K):beta d A C0 Z=mkSix d A (betaCoords C0 Z):=by
  ext
  · change AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d))=
      AdjoinRoot.mk (cubicP d) (quad (C0*Z) (-C0) 0)
    simp only [quad,map_add,map_mul,map_neg,map_zero,zero_mul,add_zero,AdjoinRoot.mk_C]
    rw [show AdjoinRoot.mk (cubicP d) X=AdjoinRoot.root (cubicP d) from rfl]
    ring
  · change (0:AdjoinRoot (cubicP d))=AdjoinRoot.mk (cubicP d) (quad 0 0 0)
    simp [quad]

def betaTri (A C0 Z:K):Tri A:=inputTri A (betaCoords C0 Z)

theorem Tmap_beta (f:K→+*L)(A C0 Z:K):
    Tmap f A (betaTri A C0 Z)=betaTri (f A) (f C0) (f Z):=by
  unfold betaTri
  rw [Tmap_input]
  congr 1
  funext i
  fin_cases i
  · exact map_mul f C0 Z
  · exact map_neg f C0
  · exact map_zero f
  · exact map_zero f
  · exact map_zero f
  · exact map_zero f

theorem betaNorm_tri (d A C0 Z:K)(w:Tri A)
    (h:mkSix d A (triCoords A w)*star (mkSix d A (triCoords A w))=beta d A C0 Z):
    triMul d A w (triStar A w)=betaTri A C0 Z:=by
  apply liftTri_inj d A
  have H:=congrArg (phi d A) h
  rw [map_mul,phi_input,phi_star_input,input_coords,←lift_mul,beta_repr,phi_input] at H
  exact H

theorem betaNorm_tri_converse (d A C0 Z:K)(w:Tri A)
    (h:triMul d A w (triStar A w)=betaTri A C0 Z):
    mkSix d A (triCoords A w)*star (mkSix d A (triCoords A w))=beta d A C0 Z:=by
  apply phi_inj d A
  rw [map_mul,phi_input,phi_star_input,input_coords,←lift_mul,h,beta_repr,phi_input]
  rfl

/-- Same original cubic/quadratic norm of the global Hasse witness
    transports to the original local field, not merely to an abstract
    coordinate polynomial. -/
theorem beta_norm_base_change (f:K→+*L)(d A C0 Z:K)(w:Tri A)
    (h:mkSix d A (triCoords A w)*star (mkSix d A (triCoords A w))=beta d A C0 Z):
    mkSix (f d) (f A) (triCoords (f A) (Tmap f A w))*
      star (mkSix (f d) (f A) (triCoords (f A) (Tmap f A w)))=beta (f d) (f A) (f C0) (f Z):=by
  apply betaNorm_tri_converse
  have H:=congrArg (Tmap f A) (betaNorm_tri d A C0 Z w h)
  rw [Tmap_mul,Tmap_star,Tmap_beta] at H
  exact H

theorem local_seed_beta (p:PrimePlace)(d A C0 Z:ℚ)(w:Tri A)
    (h:mkSix d A (triCoords A w)*star (mkSix d A (triCoords A w))=beta d A C0 Z):
    localSeed p d A w*star (localSeed p d A w)=beta (d:LF p) (A:LF p) (C0:LF p) (Z:LF p):=
  beta_norm_base_change (Rat.castHom (LF p)) d A C0 Z w h

#print axioms beta_norm_base_change
#print axioms local_seed_beta
end D5BetaBaseChange
