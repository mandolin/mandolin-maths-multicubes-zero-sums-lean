import D5RayActualQuadraticField
namespace D5RayActualSplitField
open D5RayQuadraticCubicIrred D5RayActualGroup D5RaySigned D5RayOrbit
variable {K:Type*}[Field K][CharZero K][Algebra ℚ K][Normal ℚ K]
theorem split_fiber (τ ρ:Fin 3→K)(hτ:Function.Injective τ)(hroot:∀i,(τ i)^3= -1/4)
    (c s D t r:ℚ)(hc:c≠0)(hD:D≠0)(ht:t≠0)
    (hρ:∀i,(ρ i)^2=(algebraMap ℚ K c)*(algebraMap ℚ K s-τ i))
    (hsq:c^3*(s^3+1/4)=D*t^2)(hr:r^2=D)
    {A:Type*}[CommGroup A](f:Aut ℚ K→*A)(g:Aut ℚ K):
    let d:=dataOf τ ρ hτ hroot c s D t r hc hD ht hρ hsq hr
    ∃k:Aut ℚ K,f k=f g∧admissible (encode d k)∧
      ∀i,iterHom k.toRingHom (orbitLen (encode d k) i) (ρ i)=ρ i:=by
  exact source_actual_fiber (Or.inl (Module.finrank_self ℚ)) τ ρ hτ hroot c s D t r hc hD ht hρ hsq hr f g
/-- Actual rational polynomial for the six conjugate ±rho values; this
makes the finite normal extension in the original argument explicit. -/
noncomputable def rootPoly (c s:ℚ):Polynomial ℚ:=
  (Polynomial.X^2-Polynomial.C (c*s))^3-Polynomial.C (c^3/4)
theorem rho_is_root (τ ρ:K)(c s:ℚ)(ht:τ^3= -1/4)
    (hρ:ρ^2=(algebraMap ℚ K c)*(algebraMap ℚ K s-τ)):
    Polynomial.eval₂ (algebraMap ℚ K) ρ (rootPoly c s)=0 ∧
    Polynomial.eval₂ (algebraMap ℚ K) (-ρ) (rootPoly c s)=0:=by
  have H:(ρ^2-(algebraMap ℚ K c)*(algebraMap ℚ K s))= -(algebraMap ℚ K c)*τ:=by rw [hρ];ring
  have HH:((-(algebraMap ℚ K c))*τ)^3=(algebraMap ℚ K c)^3/4:=by rw [mul_pow,ht];ring
  simp at H HH
  constructor <;> simp [rootPoly,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C,map_mul,map_pow,map_div₀,map_ofNat] <;> rw [H,HH,sub_self]
#print axioms split_fiber
#print axioms rho_is_root
end D5RayActualSplitField


