import D5HasseSeedFromAllPlaces
import D5RayFinalSameTarget
namespace D5ActualWNormSeed
open Polynomial D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge D5ResidueCubic
open D5ActualAllPlaces D5ActualLocalFivePlus D5HasseFromActualPlaces D5HasseSeedCoeffs D5PhasePolynomial D5ActualGuard D5PhaseReplay D5HasseSeedFromAllPlaces
/-- The existing all-place Hasse seed from the SAME actual ordered W,
    using the true paired conic identity and all genuine integer
    guards. Z≠0 is obtained by additional finite second-ray avoidance. -/
theorem same_W_seed (W:Fin 5→ℤ)
    (hC:W 0^3+W 1^3+W 2^3+W 3^3+W 4^3=0)
    (hU:W 0+W 2≠0)(hV:W 1+W 3≠0)(hS:(W 0+W 2)+(W 1+W 3)≠0)
    (hZ:W 4≠0)(hN:(W 0+W 2)^3+(W 1+W 3)^3+4*W 4^3≠0)
    (hRay:RayConditions (-(((W 0:ℚ)+W 2)^3+((W 1:ℚ)+W 3)^3)/4)
        ((W 0:ℚ)+W 2) ((W 1:ℚ)+W 3) (-4/3) (W 4:ℚ))
    (hEmb:∀ (f:Polynomial ℚ)(hf:Irreducible f),letI:Fact (Irreducible f):=⟨hf⟩
       HasPadicEmbeddings f)
    (hHasse:∀ (f:Polynomial ℚ)(hf:Irreducible f),letI:Fact (Irreducible f):=⟨hf⟩
       HasseNormLaw f):
    let U:ℚ:=W 0+W 2
    let V:ℚ:=W 1+W 3
    let d:= -(U^3+V^3)/4
    let Z:ℚ:=W 4
    ∃ w:Tri (U*V),mkSix d (U*V) (triCoords (U*V) w)*star (mkSix d (U*V) (triCoords (U*V) w))=
      beta d (U*V) ((-4/3)*V) Z:=by
  let U:ℚ:=W 0+W 2
  let V:ℚ:=W 1+W 3
  let X:ℚ:=W 0-W 2
  let Y:ℚ:=W 1-W 3
  let Z:ℚ:=W 4
  let d:= -(U^3+V^3)/4
  have hU':U≠0:=by dsimp [U];exact_mod_cast hU
  have hV':V≠0:=by dsimp [V];exact_mod_cast hV
  have hS':U+V≠0:=by dsimp [U,V];exact_mod_cast hS
  have hZ':Z≠0:=by dsimp [Z];exact_mod_cast hZ
  have hN':U^3+V^3+4*Z^3≠0:=by dsimp [U,V,Z];exact_mod_cast hN
  have Hq:0<U^2-U*V+V^2:=by
    have hU2:0<U^2:=sq_pos_of_ne_zero hU'
    nlinarith [sq_nonneg (U-V),sq_nonneg V]
  have Hd:d≠0:=by
    unfold d
    apply div_ne_zero _ (by norm_num)
    apply neg_ne_zero.mpr
    rw [show U^3+V^3=(U+V)*(U^2-U*V+V^2) by ring]
    exact mul_ne_zero hS' (ne_of_gt Hq)
  have hD:4*d= -(U^3+V^3):=by unfold d;ring
  have hz:d≠Z^3:=by intro E;apply hN';linear_combination hD-4*E
  have HC:(W 0:ℚ)^3+(W 1:ℚ)^3+(W 2:ℚ)^3+(W 3:ℚ)^3+(W 4:ℚ)^3=0:=by exact_mod_cast hC
  have hconic:V*Y^2+U*X^2=(-4/3)*(Z^3-d):=by
    dsimp [U,V,X,Y,Z,d]
    linear_combination (4/3:ℚ)*HC
  exact seed d U V (-4/3) Z X Y Hd hU' hV' hZ' hD rfl hz hconic hRay hEmb hHasse
#print axioms same_W_seed
end D5ActualWNormSeed
