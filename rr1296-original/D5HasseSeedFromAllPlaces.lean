import D5HasseFromActualPlaces
import D5HasseSeedCoeffs
namespace D5HasseSeedFromAllPlaces
open Polynomial D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge D5ResidueCubic
open D5ActualAllPlaces D5ActualLocalFivePlus D5HasseFromActualPlaces D5HasseSeedCoeffs D5PhasePolynomial D5ActualGuard D5PhaseReplay

/-- Exact common rational input local conditions, on the actual
    ordered pairs selected by the original two ray moves. -/
def RayConditions (d U V c Z:ℚ):Prop:=∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
    (p=2∨p=3→LocalRec p) ∧
    (5≤p→Padic.valuation (V:ℚ_[p])≤Padic.valuation (U:ℚ_[p])→
      OrderedTest (d:ℚ_[p]) (U:ℚ_[p]) (V:ℚ_[p]) (c:ℚ_[p]) (Z:ℚ_[p])) ∧
    (5≤p→Padic.valuation (U:ℚ_[p])<Padic.valuation (V:ℚ_[p])→
      OrderedTest (d:ℚ_[p]) (V:ℚ_[p]) (U:ℚ_[p]) (c:ℚ_[p]) (Z:ℚ_[p]))

/-- Global seed for original W, with explicit deep theorem interfaces.
    Actual field factors, actual completions, both real and all p
    local norm witnesses are produced and tied to the SAME target.
    Hasse/reciprocity and ray existence are not smuggled into axioms. -/
theorem seed (d U V c Z X Y:ℚ)
    (hd:d≠0)(hU:U≠0)(hV:V≠0)(hZ:Z≠0)(hD:4*d= -(U^3+V^3))(hc:c= -4/3)(hz:d≠Z^3)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))
    (hRay:RayConditions d U V c Z)
    (hEmb:∀ (f:Polynomial ℚ)(hf:Irreducible f),letI:Fact (Irreducible f):=⟨hf⟩
      HasPadicEmbeddings f)
    (hHasse:∀ (f:Polynomial ℚ)(hf:Irreducible f),letI:Fact (Irreducible f):=⟨hf⟩
      HasseNormLaw f):
    ∃ w:Tri (U*V),mkSix d (U*V) (triCoords (U*V) w)*star (mkSix d (U*V) (triCoords (U*V) w))=
      beta d (U*V) (c*V) Z:=by
  have hcn:c≠0:=by rw [hc];norm_num
  have hFin (p:ℕ)(hp:p.Prime):letI:Fact p.Prime:=⟨hp⟩
      ∃ w:Six (d:ℚ_[p]) ((U*V:ℚ):ℚ_[p]),w*star w=beta (d:ℚ_[p]) ((U*V:ℚ):ℚ_[p]) ((c*V:ℚ):ℚ_[p]) (Z:ℚ_[p]):=by
    letI:Fact p.Prime:=⟨hp⟩
    have HC:(V:ℚ_[p])*(Y:ℚ_[p])^2+(U:ℚ_[p])*(X:ℚ_[p])^2=(c:ℚ_[p])*((Z:ℚ_[p])^3-(d:ℚ_[p])):=by exact_mod_cast hC
    have HD:4*(d:ℚ_[p])= -((U:ℚ_[p])^3+(V:ℚ_[p])^3):=by exact_mod_cast hD
    have hc':(c:ℚ_[p])= -4/3:=by exact_mod_cast hc
    obtain ⟨hr,ht,hu⟩:=hRay p hp
    have HH:=all_finite (d:ℚ_[p]) (U:ℚ_[p]) (V:ℚ_[p]) (c:ℚ_[p]) (Z:ℚ_[p]) (X:ℚ_[p]) (Y:ℚ_[p])
      (by exact_mod_cast hU) (by exact_mod_cast hV) (by exact_mod_cast hZ) HD hc' (by exact_mod_cast hz) HC hr ht hu
    have E:((U*V:ℚ):ℚ_[p])=(U:ℚ_[p])*(V:ℚ_[p]):=Rat.cast_mul _ _
    rw [E]
    simpa only [Rat.cast_mul] using HH
  have hReal:∃ w:Six (d:ℝ) ((U*V:ℚ):ℝ),w*star w=beta (d:ℝ) ((U*V:ℚ):ℝ) ((c*V:ℚ):ℝ) (Z:ℝ):=by
    have HC:(V:ℝ)*(Y:ℝ)^2+(U:ℝ)*(X:ℝ)^2=(c:ℝ)*((Z:ℝ)^3-(d:ℝ)):=by exact_mod_cast hC
    have HH:=all_infinite (d:ℝ) (U:ℝ) (V:ℝ) (c:ℝ) (Z:ℝ) (X:ℝ) (Y:ℝ)
      (by exact_mod_cast hd) (by exact_mod_cast hU) (by exact_mod_cast hV) (by exact_mod_cast hcn) (by exact_mod_cast hz) HC
    have E:((U*V:ℚ):ℝ)=(U:ℝ)*(V:ℝ):=Rat.cast_mul _ _
    rw [E]
    simpa only [Rat.cast_mul] using HH
  apply actual_factor_seed d (U*V) (c*V) Z hd (by norm_num)
  intro f hf hm hdiv
  letI:Fact (Irreducible f):=⟨hf⟩
  obtain ⟨a,b,hab⟩:=local_to_factor_hasse f d (U*V) (c*V) Z hdiv
      (mul_ne_zero hU hV) (mul_ne_zero hcn hV) (sub_ne_zero.mpr (Ne.symm hz)) (hEmb f hf) (hHasse f hf) hFin hReal
  refine ⟨a,b,?_⟩
  simp only [map_mul,map_sub,AdjoinRoot.mk_C] at hab ⊢
  exact hab

#print axioms seed
end D5HasseSeedFromAllPlaces
