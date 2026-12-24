import D5ActualFirstPrepare
import D5ActualSecondPrepare
import D5RayFinalSameTarget
namespace D5ActualTwoRayPrepare
open D5ActualFirstPrepare D5ActualSecondPrepare D5RaySelectionInterface D5RayFinalSameTarget D5HasseSeedFromAllPlaces D5ActualAllPlaces D5RayFirstGlobalWitness D5RayMove

/-- A single actual original P0 feeds the actual first and second
    center selections. All p share the same Q and W. The only deep
    arithmetic hypotheses here are the explicit ray selector and
    very small prime local reciprocity law already isolated. -/
theorem both_prepare (law:FiveRaySelectionLaw)(x y w l z:ℤ)(c:Fin 5→ℤ)
    (hC:x^3+y^3+w^3+l^3+z^3=0)(hPrim:∑ i,c i*(![x,y,w,l,z]:Fin 5→ℤ) i=1)
    (hu:x+y≠0)(hv:w+l≠0)(hs:x+y+w+l≠0)(hyw:y+w≠0)
    (hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0)
    (hRec:∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
       p=2∨p=3→LocalRec p):
    ∃ a b d:ℤ,a≠0∧0<d∧(x+y)*a^2+(w+l)*b^2≠0∧
      ∃ Q:Fin 5→ℤ,(∀ i,YInt x y w l z a b i=d*Q i)∧
        Q 0+Q 2≠0∧
      ∃ a2 k2 d2:ℤ,a2≠0∧0<d2∧a2^2+(Q 1+Q 4)*(Q 0+Q 2)*k2^2≠0∧
      ∃ W:Fin 5→ℤ,(∀ i,secondW Q a2 k2 i=d2*W i)∧
        W 0^3+W 1^3+W 2^3+W 3^3+W 4^3=0∧
        let U:=W 0+W 2
        let V:=W 1+W 3
        let Z:=W 4
        U≠0∧V≠0∧U+V≠0∧U^3+V^3+4*Z^3≠0∧
        RayConditions (-((U:ℚ)^3+(V:ℚ)^3)/4) (U:ℚ) (V:ℚ) (-4/3) (Z:ℚ):=by
  obtain ⟨a,b,d,ha,hd,hD,Q,cQ,hY,hPri,hCQ,hB,hA,hv',hK',hAt⟩:=first_prepare law x y w l z c hC hPrim hu hv hs hyw hK
  obtain ⟨a2,k2,d2,ha2,hd2,hD2,W,cW,hW,hPriW,hCW,hU,hV,hS,hN,hAtW⟩:=second_prepare law Q hCQ hB hA hv' hK' hAt
  refine ⟨a,b,d,ha,hd,hD,Q,hY,hB,a2,k2,d2,ha2,hd2,hD2,W,hW,hCW,hU,hV,hS,hN,?_⟩
  exact final_ray_conditions W _ _ _ _ _ rfl rfl rfl hU hV (by ring) rfl hAtW hRec
#print axioms both_prepare
end D5ActualTwoRayPrepare
