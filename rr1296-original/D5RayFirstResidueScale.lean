import D5RayFirstResidue
namespace D5RayFirstResidueScale
open D5RayFirstResidue D5RayFirstAxisRoute
variable {p:ℕ}[Fact p.Prime]
local notation "K" => ZMod p

theorem firstAt_scale (P Q:Fin 5→K)(u:K)(hu:u≠0)(h:∀ i,P i=u*Q i)
    (H:FirstAt P):FirstAt Q:=by
  have HB:P 0+P 2=u*(Q 0+Q 2):=by rw [h,h,←mul_add]
  have HA:P 1+P 3=u*(Q 1+Q 3):=by rw [h,h,←mul_add]
  have HD:P 0-P 2=u*(Q 0-Q 2):=by rw [h,h,←mul_sub]
  have HJ:(P 1+P 4)*(P 4+P 3)=u^2*((Q 1+Q 4)*(Q 4+Q 3)):=by rw [h,h,h];ring
  rcases H with H|H
  · left
    refine ⟨?_,?_⟩
    · intro E
      exact H.1 (by rw [HB,E,mul_zero])
    · rcases H.2 with H|H|H
      · exact Or.inl (fun E=>H (by rw [HA,E,mul_zero]))
      · exact Or.inr (Or.inl (fun E=>H (by rw [HD,E,mul_zero])))
      · exact Or.inr (Or.inr (fun E=>H (by rw [HJ,E,mul_zero])))
  · right
    obtain ⟨hB,hA,hSq⟩:=H
    rw [HB] at hB
    have hB':Q 0+Q 2=0:=(mul_eq_zero.mp hB).resolve_left hu
    have hA':Q 1+Q 3≠0:=by intro E;exact hA (by rw [HA,E,mul_zero])
    have hR:P 4/(P 1+P 3)=Q 4/(Q 1+Q 3):=by rw [HA,h 4,mul_div_mul_left _ _ hu]
    rw [hR] at hSq
    exact ⟨hB',hA',hSq⟩
#print axioms firstAt_scale
end D5RayFirstResidueScale
