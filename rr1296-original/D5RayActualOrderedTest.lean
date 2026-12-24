import D5RayOutsideFirst
import D5RayUnitValuation
import D5ResidueCubic
namespace D5RayActualOrderedTest
open Polynomial D5ActualLocalRay D5ResidueCubic
variable {K:Type*}[Field K]

/-- Explicit D-root square in each actual irreducible factor of
    X³+1/4, including the factor where beta may vanish. -/
theorem D2_factor_square (f:Polynomial K)(hf:Irreducible f)
    (hdiv:f∣cub (-1/4:K))(h3:(3:K)≠0)(h4:(4:K)≠0):
    ∃ a:AdjoinRoot f,a^2=AdjoinRoot.mk f (C (-4/3:K)*(C (-1:K)-X)):=by
  letI:Fact (Irreducible f):=⟨hf⟩
  let e:=AdjoinRoot.of f
  let θ:=AdjoinRoot.root f
  have H:AdjoinRoot.mk f (cub (-1/4:K))=0:=AdjoinRoot.mk_eq_zero.mpr hdiv
  change AdjoinRoot.mk f (X^3-C (-1/4:K))=0 at H
  rw [map_sub,map_pow,AdjoinRoot.mk_C] at H
  have hθ:θ^3=e (-1/4:K):=sub_eq_zero.mp H
  have H4:4*θ^3+1=0:=by
    rw [hθ,←map_ofNat e 4,←map_mul,show (1:AdjoinRoot f)=e 1 from (map_one e).symm,←map_add]
    have E:4*(-1/4:K)+1=0:=by field_simp;ring
    rw [E,map_zero]
  have h3':(3:AdjoinRoot f)≠0:=by
    rw [←map_ofNat e 3]
    exact e.injective.ne h3 |> fun H=>by simpa only [map_zero] using H
  have E:=local_D2_square θ H4 h3'
  refine ⟨(2+4*θ-4*θ^2)/3,?_⟩
  rw [map_mul,map_sub,AdjoinRoot.mk_C,AdjoinRoot.mk_C]
  have Hc:e (-4/3:K)=(-4/3:AdjoinRoot f):=by simp only [map_div₀,map_neg,map_ofNat]
  rw [Hc,map_neg,map_one]
  exact E

theorem squared_unit (f:Polynomial K)(hf:Irreducible f)(q:Polynomial K)
    (h:∃ a:AdjoinRoot f,a^2=AdjoinRoot.mk f q)(hu:IsUnit (AdjoinRoot.mk f q)):
    ∃ a:AdjoinRoot f,IsUnit a∧a^2=AdjoinRoot.mk f q:=by
  letI:Fact (Irreducible f):=⟨hf⟩
  obtain ⟨a,ha⟩:=h
  refine ⟨a,?_,ha⟩
  apply isUnit_iff_ne_zero.mpr
  intro E
  rw [E,zero_pow (by decide:2≠0)] at ha
  exact (isUnit_iff_ne_zero.mp hu) ha.symm

#print axioms D2_factor_square
#print axioms squared_unit
end D5RayActualOrderedTest
