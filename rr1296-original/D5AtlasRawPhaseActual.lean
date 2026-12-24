import D5AtlasRawTargetIFT
import D5AtlasRawPhaseContinuity
import D5BetaBaseChange
namespace D5AtlasRawPhaseActual
open D5AtlasRawInitialActual D5AtlasRawCubicRatio D5AtlasRawAxes D5AtlasRawNormReady D5AtlasRawTargetIFT
open D5AtlasRawPhaseIFT D5ActualGuard D5SixNormBridge D5SixNormLaws D5PhasePolynomial D5PhaseReplay
open D5NormCoeffExact D5NormDivisibility D5OuterLocalBridge D5RayMove D5BetaBaseChange QuadraticAlgebra
variable {K:Type*}[Field K]
def scalarCoords (A:K)(L:Q A)(w:V6 K):V6 K:=triCoords A (triScale A L (inputTri A w))
theorem scalar_coords (d A:K)(L:Q A)(w:V6 K):
    mkSix d A (scalarCoords A L w)=scalar d A L*mkSix d A w:=by
  apply phi_inj d A
  rw [map_mul,phi_scalar,phi_input,phi_input,scalarCoords,input_coords,lift_scale]
theorem real_beta_norm (d A C0 Z:K):
    sixNorm d A (beta d A C0 Z)=QuadraticAlgebra.C (C0^3*(Z^3-d)):=by
  rw [beta_repr,phase_norm,betaCoords,triNorm,inputTri]
  change N (QuadraticAlgebra.C d:Q A) ⟨C0*Z,0⟩ ⟨-C0,0⟩ ⟨0,0⟩=_
  change N (algebraMap K (Q A) d) (algebraMap K (Q A) (C0*Z)) (algebraMap K (Q A) (-C0)) (algebraMap K (Q A) 0)=_
  rw [D5QuadraticCubicNorm.N_map,QuadraticAlgebra.C_eq_algebraMap]
  congr 1
  unfold N
  ring
theorem actual_norm_beta (d A C0 Z:K)(w:V6 K)
    (H:mkSix d A w*star (mkSix d A w)=beta d A C0 Z):
    QuadraticAlgebra.norm (sixNorm d A (mkSix d A w))=C0^3*(Z^3-d):=by
  have E:=congrArg (sixNorm d A) H
  rw [map_mul,sixNorm_star,real_beta_norm, norm_mul_star] at E
  exact congrArg QuadraticAlgebra.re E
def Hraw (T:Fin 5→K):Q (U T*V T):=
  QuadraticAlgebra.C ((-4/3)*V T)*⟨V T*Y T,X T⟩
theorem Hraw_norm [CharZero K](T:Fin 5→K)(hC:cube T=0):
    QuadraticAlgebra.norm (Hraw T)=((-4/3)*V T)^3*((Z T)^3-dRaw T):=by
  have h:= (true_pair_conic T hC).2
  unfold Hraw
  simp [QuadraticAlgebra.norm_def,re_mul,im_mul]
  linear_combination ((-4/3:K)*V T)^2*V T*h
/-- Exact original beta witness and same true target yield the
norm equality of the actual N and H0, not independent existence. -/
theorem norm_Hraw_same [CharZero K](T:Fin 5→K)(hC:cube T=0)(w:V6 K)
    (H:mkSix (dRaw T) (U T*V T) w*star (mkSix (dRaw T) (U T*V T) w)=
      beta (dRaw T) (U T*V T) ((-4/3)*V T) (Z T)):
    QuadraticAlgebra.norm (Hraw T)=QuadraticAlgebra.norm (sixNorm (dRaw T) (U T*V T) (mkSix (dRaw T) (U T*V T) w)):=by
  rw [Hraw_norm T hC,actual_norm_beta _ _ _ _ _ H]
/-- Explicit inverse of a unit in the varying quadratic algebra. -/
def invQ (A:K)(L:Q A):Q A:=star L*QuadraticAlgebra.C (QuadraticAlgebra.norm L)⁻¹
theorem invQ_mul (A:K)(L:Q A)(hL:QuadraticAlgebra.norm L≠0):
    L*invQ A L=1:=by rw [invQ,←mul_assoc,norm_mul_star,C_inv_norm A L hL]
theorem invQ_unit (A:K)(L:Q A)(hL:QuadraticAlgebra.norm L≠0):IsUnit L:=
  isUnit_of_mul_isUnit_left (by rw [invQ_mul A L hL];exact isUnit_one)
/-- Build unscaled square-norm witness at the exact original
physical phase point. Its cubic norm lies on the original phase. -/
theorem unscale (d A C0 Z:K)(H0:Q A)(w:V6 K)(L:Q A)
    (hL:QuadraticAlgebra.norm L≠0)
    (HB:mkSix d A w*star (mkSix d A w)=(scalar d A L*star (scalar d A L))*beta d A C0 Z)
    (HN:sixNorm d A (mkSix d A w)=(L*star L)*L*H0):
    let s:=scalarCoords A (invQ A L) w
    scalarCoords A L s=w ∧
    mkSix d A s*star (mkSix d A s)=beta d A C0 Z ∧
    sixNorm d A (mkSix d A s)*L=H0*star L:=by
  let s:=scalarCoords A (invQ A L) w
  have Hs:scalar d A L*mkSix d A s=mkSix d A w:=by
    dsimp only [s]
    rw [scalar_coords,←mul_assoc,←map_mul,invQ_mul A L hL,map_one,one_mul]
  have hS:scalarCoords A L s=w:=mkSix_inj d A _ _ (by rw [scalar_coords,Hs])
  have hUnit:IsUnit L:=invQ_unit A L hL
  have hU:IsUnit (scalar d A L*star (scalar d A L)):=(hUnit.map (scalar d A)).mul (hUnit.map (scalar d A)).star
  refine ⟨hS,?_,?_⟩
  · apply hU.mul_left_cancel
    calc
      _=(scalar d A L*mkSix d A s)*star (scalar d A L*mkSix d A s):=by rw [star_mul];ring
      _=_:=by rw [Hs,HB]
  · have E:=congrArg (sixNorm d A) Hs
    rw [map_mul,sixNorm_scalar,HN] at E
    apply (hUnit.pow 2).mul_left_cancel
    calc
      _=L^3*sixNorm d A (mkSix d A s):=by ring
      _=_:=by rw [E];ring
/-- The exact two source phase equations reconstructed on the same
six coordinates, after a continuous choice of lambda. -/
theorem rescale_phase (d A C0 Z:K)(H0 L:Q A)(s:V6 K)
    (HB:mkSix d A s*star (mkSix d A s)=beta d A C0 Z)
    (HP:sixNorm d A (mkSix d A s)*L=H0*star L):
    let w:=scalarCoords A L s
    mkSix d A w*star (mkSix d A w)=(scalar d A L*star (scalar d A L))*beta d A C0 Z∧
      sixNorm d A (mkSix d A w)=(L*star L)*L*H0:=by
  dsimp only
  rw [scalar_coords]
  refine ⟨?_,?_⟩
  · rw [star_mul,←HB];ring
  · rw [map_mul,sixNorm_scalar]
    calc
      _=L^2*(sixNorm d A (mkSix d A s)*L):=by ring
      _=_:=by rw [HP];ring
#print axioms scalar_coords
#print axioms actual_norm_beta
#print axioms norm_Hraw_same
#print axioms invQ_mul
#print axioms unscale
#print axioms rescale_phase
end D5AtlasRawPhaseActual


