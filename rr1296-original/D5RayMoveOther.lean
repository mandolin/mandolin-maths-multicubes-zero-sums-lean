import D5RayMove
namespace D5RayMoveOther
open D5RayMove
variable {K:Type*}[Field K]

theorem first_D_zero_BA_units (x y w l z a b:K)
    (hu:x+y≠0)(hv:w+l≠0)(hs:(x+y)+(w+l)≠0)
    (hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0)
    (hpair:a≠0∨b≠0)(hD:firstD x y w l a b=0):
    let Q:=firstQ x y w l z a b
    Q 0+Q 2≠0 ∧ Q 1+Q 3≠0 := by
  obtain ⟨ha,hb,hab,hdiff,hJ⟩:=first_D_zero_units (x+y) (w+l) (x-y) (w-l) a b hu hv hs hK hpair hD
  simp [firstQ,hD]
  constructor
  · have H: -(firstJ x y w l a b*a)+ -(firstJ x y w l a b*b) =
      -firstJ x y w l a b*(a+b):=by ring
    rw [H]
    exact mul_ne_zero (neg_ne_zero.mpr hJ) hab
  · rw [←mul_add]
    exact mul_ne_zero hJ hab

theorem second_V_zero_ratio (Q:Fin 5→K)(a k:K)
    (hB:Q 0+Q 2≠0)
    (hD:a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2≠0)
    (hV:secondW Q a k 1+secondW Q a k 3=0):
    let W:=secondW Q a k
    W 0+W 2≠0 ∧ W 4/(W 0+W 2)=(Q 1+Q 4+Q 3)/(Q 0+Q 2) := by
  obtain ⟨HU,_⟩:=second_actual_UV Q a k
  dsimp at HU ⊢
  rw [HU]
  refine ⟨mul_ne_zero hB hD,?_⟩
  have H:secondW Q a k 4=(a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2)*(Q 1+Q 4+Q 3):=by
    simp [secondW] at hV ⊢
    linear_combination -hV
  rw [H, mul_comm (Q 0+Q 2)]
  exact mul_div_mul_left _ _ hD

#print axioms first_D_zero_BA_units
#print axioms second_V_zero_ratio
end D5RayMoveOther
