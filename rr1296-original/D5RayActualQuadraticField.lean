import D5RayQuadraticCubicIrred
import D5RayIntegralLattice
namespace D5RayActualQuadraticField
open D5RayIntegralLattice D5RayQuadraticCubicIrred D5RayActualGroup D5RaySigned D5RayOrbit
variable (D:ℤ)
theorem root_square : (root D)^2=algebraMap ℚ (E D) (D:ℚ):=by
  ext <;> simp [root,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
variable [Fact (∀r:ℚ,r^2≠(D:ℚ)+0*r)]
theorem actual_degree : Module.finrank ℚ (E D)=2:=QuadraticAlgebra.finrank_eq_two (D:ℚ) 0
variable {K:Type*}[Field K][CharZero K][Algebra (E D) K][Normal (E D) K]
theorem nonsplit_fiber (τ ρ:Fin 3→K)(hτ:Function.Injective τ)(hroot:∀i,(τ i)^3= -1/4)
    (c s t:ℚ)(hc:c≠0)(hD:D≠0)(ht:t≠0)
    (hρ:∀i,(ρ i)^2=(algebraMap (E D) K (algebraMap ℚ (E D) c))*
      (algebraMap (E D) K (algebraMap ℚ (E D) s)-τ i))
    (hsq:c^3*(s^3+1/4)=(D:ℚ)*t^2)
    {A:Type*}[CommGroup A](f:Aut (E D) K→*A)(g:Aut (E D) K):
    let d:=dataOf τ ρ hτ hroot (algebraMap ℚ (E D) c) (algebraMap ℚ (E D) s)
      (algebraMap ℚ (E D) (D:ℚ)) (algebraMap ℚ (E D) t) (root D)
      ((map_ne_zero (algebraMap ℚ (E D))).2 hc)
      ((map_ne_zero (algebraMap ℚ (E D))).2 (by exact_mod_cast hD))
      ((map_ne_zero (algebraMap ℚ (E D))).2 ht) hρ
      (by simpa only [map_pow,map_mul,map_add,map_div₀,map_one,map_ofNat] using congrArg (algebraMap ℚ (E D)) hsq) (root_square D)
    ∃k:Aut (E D) K,f k=f g∧admissible (encode d k)∧
      ∀i,iterHom k.toRingHom (orbitLen (encode d k) i) (ρ i)=ρ i:=by
  exact source_actual_fiber (Or.inr (actual_degree D)) τ ρ hτ hroot _ _ _ _ _ _ _ _ hρ _ _ f g
#print axioms root_square
#print axioms actual_degree
#print axioms nonsplit_fiber
end D5RayActualQuadraticField

