import D5SixNormLaws
import D5PhaseOrdinaryScalar
namespace D5ActualPhaseInverse
open QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5Hilbert90Cubic D5PhaseOrdinaryScalar
variable {K:Type*}[Field K][Infinite K]

/-- Actual §3 inverse phase for a single same-target local solution.
    The global norm witness wstar is fixed; actual local w and L are
    specified, and all cubic norm equations use the genuine sixNorm.
    Output actual original δ and ordinary nonzero scalar R. -/
theorem inverse_same_target (d A:K)(hd:d≠0)(hA:A≠0)(h2:(2:K)≠0)(h3:(3:K)≠0)
    (wstar w:Six d A)(L eta0 H0:Q A)
    (hwstar:IsUnit wstar)(hL:IsUnit L)(hEta0:IsUnit eta0)(hH0:IsUnit H0)
    (hW:w*star w=(scalar d A L*star (scalar d A L))*(wstar*star wstar))
    (hN:sixNorm d A w=(L*star L)*L*H0)
    (hStar:sixNorm d A wstar*star eta0=H0*eta0):
    ∃ δ:Six d A,∃ R:K,IsUnit δ ∧ R≠0 ∧
      w*star δ=scalar d A L*wstar*δ ∧
      star (eta0*sixNorm d A δ)=(QuadraticAlgebra.C R)*L:=by
  let D:=scalar d A L*wstar
  have hD:IsUnit D:=(hL.map (scalar d A)).mul hwstar
  have hW':w*star w=D*star D:=by rw [hW];unfold D;rw [star_mul];ring
  let k:Six d A:=((hD.unit⁻¹: (Six d A)ˣ):Six d A)
  have hk:k*D=1:=by
    calc
      _=k*(hD.unit:Six d A):=congrArg (fun z:Six d A=>k*z) hD.unit_spec.symm
      _=1:=Units.inv_mul _
  have hks:star D*star k=1:=by
    calc
      _=star (k*D):=(star_mul k D).symm
      _=1:=by rw [hk,star_one]
  let u:=w*k
  have hu:u*star u=1:=by
    unfold u
    rw [star_mul]
    calc
      _=(w*star w)*k*star k:=by ring
      _=(k*D)*(star D*star k):=by rw [hW'];ring
      _=1:=by rw [hk,hks,one_mul]
  have huN:QuadraticAlgebra.norm u=1:=by
    apply QuadraticAlgebra.algebraMap_injective
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,hu,map_one]
  have huN':u.re^2+AdjoinRoot.of (D5NormCoeffExact.cubicP d) A*u.im^2=1:=by
    rw [QuadraticAlgebra.norm_def] at huN
    linear_combination huN
  obtain ⟨δ,hδ,hEq⟩:=actual_hilbert90_cubic d A hd hA h2 h3 u huN'
  have hReplay:w*star δ=D*δ:=by
    calc
      _=D*(u*star δ):=by unfold u;calc
        _=(k*D)*(w*star δ):=by rw [hk,one_mul]
        _=_:=by ring
      _=D*δ:=congrArg (fun z:Six d A=>D*z) hEq.symm
  have hNReplay:=congrArg (sixNorm d A) hReplay
  simp only [D,map_mul,sixNorm_scalar,sixNorm_star,hN] at hNReplay
  let x:=eta0*sixNorm d A δ
  have hx:IsUnit x:=hEta0.mul (hδ.map (sixNorm d A))
  have hCross:L^3*x=(L*star L)*L*star x:=by
    apply hH0.mul_left_cancel
    unfold x
    rw [star_mul]
    linear_combination -star eta0*hNReplay-L^3*(sixNorm d A δ)*hStar
  obtain ⟨R,hR,hR'⟩:=ordinary_R_from_cubes A L x h2 hL hx hCross
  exact ⟨δ,R,hδ,hR,hReplay,hR'⟩

#print axioms inverse_same_target
end D5ActualPhaseInverse
