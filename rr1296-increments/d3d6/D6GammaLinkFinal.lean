import D6GammaLinkAll
namespace AtlasD6GammaLinkFinal
open AtlasD6GammaLinkActual AtlasD6GammaLinkAll AtlasD6GammaLanes AtlasD6GammaJoint AtlasD6GammaActualFrontLane AtlasD6GammaSplitJSource AtlasD6GammaRawFirst
theorem cube_int (s H x a b q C L v0 v1 v2 j b0 c0 lam mu:ℤ)(sh:Fin 7→ℤ)
 (hx:x^3=2*(s^6-H^6)+a*b*(2*q)):
 cube s H x a b q C L v0 v1 v2 j b0 c0 lam mu sh=0:=by
 let φ:ℤ→+*ℚ:=Int.castRingHom ℚ
 have h:=congrArg φ hx
 simp only [map_add,map_mul,map_sub,map_pow,map_ofNat] at h
 have hz:=cube_all_field (φ s) (φ H) (φ x) (φ a) (φ b) (φ q) (φ C) (φ L) (φ v0) (φ v1) (φ v2) (φ j) (φ b0) (φ c0) (φ lam) (φ mu) (fun i=>φ (sh i)) h
 rw [←cube_map φ s H x a b q C L v0 v1 v2 j b0 c0 lam mu sh] at hz
 apply Int.cast_injective (α:=ℚ)
 exact hz.trans (map_zero φ).symm
variable {K:Type*}[CommRing K]
def actualFinal (s H Z a b q C L v0 v1 v2 j b0 c0 lam mu t a1 tail:K)(sh:Fin 7→K):Fin 5→K:=
 let A:=ca s H (2*Z) a b q
 let B:=cb s H (2*Z) a b q
 jointOut A B (frontJ A s H C L v0 v1 v2) (splitJ B s H j b0 c0) lam mu t a1 tail sh
theorem gamma_link_int (s H Z a b q C L v0 v1 v2 j b0 c0 lam mu t a1 tail:ℤ)(sh:Fin 7→ℤ)
 (hx:4*Z^3-s^6+H^6=q*(a*b)):
 sumCube (actualFinal s H Z a b q C L v0 v1 v2 j b0 c0 lam mu t a1 tail sh)=0:=by
 have hx':(2*Z)^3=2*(s^6-H^6)+a*b*(2*q):=by linear_combination 2*hx
 have h:=cube_int s H (2*Z) a b q C L v0 v1 v2 j b0 c0 lam mu sh hx'
 unfold actualFinal jointOut
 exact AtlasD6GammaFinal.scaled_final_cube _ _ _ _ _ h
#print axioms gamma_link_int
end AtlasD6GammaLinkFinal