import D5RayDiscriminantNonzero
import D5RaySecondSelectedOutside
namespace D5RaySecondDiscriminant
open D5RayDiscriminantNonzero D5RaySecondSelectedOutside D5RaySecondModified

theorem second_square_class (Q:Fin 5→ℤ)
    (hC:Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0)(hB:sd2 Q≠0):
    let D:ℤ:=B2 Q^2-4*A2 Q*C2 Q
    D≠0∧(-4/3:ℚ)^3*(((sn2 Q:ℚ)/sd2 Q)^3+1/4)=(D:ℚ)*((-4/3:ℚ)/(sd2 Q:ℚ)^2)^2:=by
  let q:Fin 5→ℚ:=fun i=>Q i
  have HQ:q 0^3+q 1^3+q 2^3+q 3^3+q 4^3=0:=by dsimp [q];exact_mod_cast hC
  have hBq:q 0+q 2≠0:=by simpa only [q,sd2,Int.cast_add] using (Int.cast_ne_zero.mpr hB : ((sd2 Q:ℤ):ℚ)≠0)
  let D:ℤ:=B2 Q^2-4*A2 Q*C2 Q
  have DH:3*(D:ℚ)=-(q 0+q 2)*((q 0+q 2)^3+4*(q 1+q 4+q 3)^3):=by
    have H:=modified_discriminant q HQ
    simpa only [D,B2,A2,C2,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_neg,Int.cast_pow,Int.cast_ofNat,q,add_assoc] using H
  have HD:(D:ℚ)=-(q 0+q 2)*((q 0+q 2)^3+4*(q 1+q 4+q 3)^3)/3:=by apply (eq_div_iff (by norm_num: (3:ℚ)≠0)).2;linear_combination DH
  refine ⟨?_,?_⟩
  · intro E
    change D=0 at E
    have H:=nonzero_discriminant (q 0+q 2) (q 1+q 4+q 3) hBq
    rw [←HD,E,Int.cast_zero] at H
    exact H rfl
  · have H:=square_class_same q HQ hBq (by norm_num) (by norm_num)
    simpa only [D,sn2,sd2,B2,A2,C2,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_neg,Int.cast_pow,Int.cast_ofNat,q,add_assoc] using H
#print axioms second_square_class
end D5RaySecondDiscriminant
