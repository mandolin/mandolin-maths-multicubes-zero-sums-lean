import D5RayFirstResidueScale
import D5RaySquareSources
import D5RayFiniteBoxes
import D5RayOldB
namespace D5RaySecondResidue
open Polynomial D5RayMove D5RayFirstAxisRoute D5RayFirstResidue D5RayToOrdered D5RaySquareSources D5RayFiniteBoxes
variable {p:ℕ}[Fact p.Prime]
local notation "K" => ZMod p

/-- Final local readiness on the true second move's primitive
    coordinates: at least one pair sum unit, and every possible
    positive odd order has its exact normalized square input. -/
def SecondAt (W:Fin 5→K):Prop:=
    let U:=W 0+W 2
    let V:=W 1+W 3
    let Z:=W 4
    (U≠0 ∧ V≠0) ∨
      (U=0 ∧ V≠0 ∧ RaySquare (-4/3:K) (Z/V)) ∨
      (U≠0 ∧ V=0 ∧ RaySquare (-4/3:K) (Z/U))

/-- At p∈S, choose actual divided center (a,k). If B vanishes,
    any nonzero a preserves the old ray witness. If B is a unit,
    the two genuine quadratic forms avoid at most 4 affine roots. -/
theorem second_S_residue (Q:Fin 5→K)(hQ:FirstAt Q)(hK:4<Fintype.card K):
    ∃ a k:K,SecondAt (secondW Q a k):=by
  rcases hQ with H|H
  · obtain ⟨hB,hG⟩:=H
    obtain ⟨a,hD,hV⟩:=second_box (Q 0+Q 2) (Q 1+Q 3) (Q 1+Q 4) (Q 0-Q 2) (Q 4+Q 3) hB hG hK
    have HU:secondW Q a 1 0+secondW Q a 1 2=(Q 0+Q 2)*(a^2+(Q 1+Q 4)*(Q 0+Q 2)):=by
      have E:=(second_actual_UV Q a 1).1
      simpa only [one_pow,mul_one] using E
    have HV:secondW Q a 1 1+secondW Q a 1 3=(Q 1+Q 3)*a^2-(Q 0+Q 2)*(Q 0-Q 2)*a+(Q 1+Q 4)*(Q 4+Q 3)*(Q 0+Q 2):=by
      have E:=(second_actual_UV Q a 1).2
      simpa only [one_pow,mul_one] using E
    refine ⟨a,1,Or.inl ⟨?_,?_⟩⟩
    · rw [HU];exact mul_ne_zero hB hD
    · rw [HV];exact hV
  · obtain ⟨hB,hA,hSq⟩:=H
    obtain ⟨hU,hV,hZ⟩:=D5RayOldB.old_B_ratio Q 1 0 hB hA one_ne_zero
    refine ⟨1,0,Or.inr (Or.inl ⟨hU,hV,?_⟩)⟩
    change RaySquare (-4/3:K) (secondW Q 1 0 4/(secondW Q 1 0 1+secondW Q 1 0 3))
    rw [hZ];exact hSq

/-- Outside S, exact second ray polynomial value V and its
    discriminant-selected sigma. No new target at this step. -/
theorem second_outside_residue (Q:Fin 5→K)(a k:K)
    (hB:Q 0+Q 2≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0)
    (hpair:a≠0∨k≠0)(h3:(3:K)≠0)(h4:(4:K)≠0)
    (hSq:secondW Q a k 1+secondW Q a k 3=0→
      RaySquare (-4/3:K) ((Q 1+Q 4+Q 3)/(Q 0+Q 2))):
    SecondAt (secondW Q a k):=by
  by_cases H:a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2=0
  · obtain ⟨hU,hV,hZ⟩:=D5RayOldB.D_zero_ratio Q a k hB hv hK hpair H
    refine Or.inr (Or.inl ⟨hU,hV,?_⟩)
    change RaySquare (-4/3:K) (secondW Q a k 4/(secondW Q a k 1+secondW Q a k 3))
    rw [hZ]
    exact D2_ray_square h3 h4
  · by_cases hV:secondW Q a k 1+secondW Q a k 3=0
    · obtain ⟨hU,hZ⟩:=D5RayMoveOther.second_V_zero_ratio Q a k hB H hV
      refine Or.inr (Or.inr ⟨hU,hV,?_⟩)
      change RaySquare (-4/3:K) (secondW Q a k 4/(secondW Q a k 0+secondW Q a k 2))
      rw [hZ];exact hSq hV
    · refine Or.inl ⟨?_,hV⟩
      rw [(second_actual_UV Q a k).1]
      exact mul_ne_zero hB H

#print axioms second_S_residue
#print axioms second_outside_residue
end D5RaySecondResidue
