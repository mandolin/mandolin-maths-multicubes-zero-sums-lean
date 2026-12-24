import RR1296D3ActualWeierstrassGeometry
namespace RR1296D3FixedWeierDisjoint
open Polynomial RR1296D3ActualWeierstrassGeometry
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem fixed_weier_opposite_disjoint (u i w : K) (hu : u^3=2) (hi : i^2= -1)
    (h2 : (weierD u i 2).eval w=0) : (weierD u i 3).eval w≠0 := by
  intro h3
  let c := center u i
  have hc6 := center_sixth u i hu hi
  have hc : c≠0 := by intro h; change center u i=0 at h; rw [h] at hc6; norm_num at hc6
  simp [weierD] at h2 h3
  change w^2-c^2=0 at h2
  change w^2+c*w+c^2=0 at h3
  have H : c*w= -2*c^2 := by linear_combination h3-h2
  have Hs := congrArg (fun x:K => x^2) H
  have H4 : 3*c^4=0 := by linear_combination -Hs+c^2*h2
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hc) H4
#print axioms fixed_weier_opposite_disjoint
end RR1296D3FixedWeierDisjoint
