import D5AtlasRawAxes
namespace D5AtlasRawSecondAxes
open D5AtlasRawAxes D5RayMove
variable {R:Type*}[CommRing R]
theorem B_axis (Q:Fin 5→R)(hB:Q 0+Q 2=0)(hA:IsUnit (Q 1+Q 3)):
    let W:=secondW Q 1 0
    U W=0 ∧ IsUnit (V W)∧Z W=Q 4∧(1:R)^2+(Q 1+Q 4)*(Q 0+Q 2)*0^2=1:=by
  rw [second_axis]
  simp [U,V,Z,swap13,add_comm,hB,hA]
theorem D2_axis (Q:Fin 5→R)(a k:R)(hD:a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2=0)
    (hB:IsUnit (Q 0+Q 2))(hk:IsUnit k)
    (hJ:IsUnit ((Q 0-Q 2)*a+(Q 1+Q 4)*(Q 1-Q 4)*k)):
    let W:=secondW Q a k
    U W=0∧IsUnit (V W)∧Y W=V W∧Z W= -V W∧X W= -2*((Q 0-Q 2)*a+(Q 1+Q 4)*(Q 1-Q 4)*k)*a:=by
  let J:=(Q 0-Q 2)*a+(Q 1+Q 4)*(Q 1-Q 4)*k
  have H:V (secondW Q a k)= -J*((Q 0+Q 2)*k):=by simp [V,secondW,hD,J];ring
  refine ⟨?_,by rw [H];exact hJ.neg.mul (hB.mul hk),?_,?_,?_⟩
  · simp [U,secondW,hD] 
  · simp [Y,V,secondW,hD]
  · simp [Z,V,secondW,hD]
  · simp [X,secondW,hD];ring
theorem extra_guard (Q:Fin 5→R)(a k:R)
    (hD:IsUnit (a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2))
    (hExtra:Q 1+Q 4-Q 3≠0):
    let W:=secondW Q a k
    Y W≠0∨Z W≠0:=by
  change Y (secondW Q a k)≠0∨Z (secondW Q a k)≠0
  by_contra! H
  have E:Y (secondW Q a k)+Z (secondW Q a k)=
      (a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2)*(Q 1+Q 4-Q 3):=by
    simp [Y,Z,secondW];ring
  rw [H.1,H.2,zero_add] at E
  exact hExtra ((hD.mul_right_eq_zero).mp E.symm)
#print axioms B_axis
#print axioms D2_axis
#print axioms extra_guard
end D5AtlasRawSecondAxes

