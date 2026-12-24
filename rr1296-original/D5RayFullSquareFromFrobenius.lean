import D5RayFrobeniusCoherent
import D5CayleyGlue
import D5CayleyActual
namespace D5RayFullSquareFromFrobenius
open D5RaySigned D5RayOrbit D5CayleyDegree D5TriRootEval D5RayFrobeniusCoherent Polynomial
variable {F K:Type*}[Field F][Fintype F][Field K]
variable (p:ℕ)[ExpChar K p]
theorem map_mulTri (φ:F→+*K)(d:F)(v w:Tri F):mapTri φ (D5CayleyDegree.mul d v w)=D5CayleyDegree.mul (φ d) (mapTri φ v) (mapTri φ w):=by simp [mapTri,D5CayleyDegree.mul,map_add,map_mul]
theorem map_norm (φ:F→+*K)(d:F)(v:Tri F):φ (D5CayleyDegree.norm d v)=D5CayleyDegree.norm (φ d) (mapTri φ v):=by simp [D5CayleyDegree.norm,D5NormDivisibility.N,mapTri,map_add,map_sub,map_mul,map_pow,map_ofNat]
/-- One simultaneous signed Frobenius gives a square in the full actual
degree-three quotient. No assumption matching orbit degrees to factors. -/
theorem actual_quotient_square (φ:F→+*K)(hcard:Fintype.card F=p)(d c σ:F)
    (τ ρ:Fin 3→K)(hinj:Function.Injective τ)(ht:∀i,τ i^3=φ d)
    (hs:∀i,ρ i^2=φ c*(φ σ-τ i))(hn:∀i,ρ i≠0)
    (g:G)(hg:admissible g)
    (Ht:∀i,frobenius K p (τ i)=τ (pos g i))
    (Hr:∀i,frobenius K p (ρ i)=signedValue ρ (pos g i) (sign g i)):
    ∃v:Tri F,IsUnit (D5CayleyActual.mkTri d v) ∧
      (D5CayleyActual.mkTri d v)^2=AdjoinRoot.mk (D5NormCoeffExact.cubicP d) (C c*(C σ-X)) := by
  obtain ⟨γ,hγ,hG⟩:=coherent p ρ g hg Hr
  obtain ⟨v,hV,hF⟩:=coherent_interpolation p τ γ hinj g Ht hG
  obtain ⟨w,hW⟩:=descendTri p φ hcard v hF
  let target:Tri F:=⟨c*σ,-c,0⟩
  have h01:τ 0≠τ 1:=fun h=>(by decide:(0:Fin 3)≠1) (hinj h)
  have h02:τ 0≠τ 2:=fun h=>(by decide:(0:Fin 3)≠2) (hinj h)
  have h12:τ 1≠τ 2:=fun h=>(by decide:(1:Fin 3)≠2) (hinj h)
  have HE (i:Fin 3):atRoot (mapTri φ (D5CayleyDegree.mul d w w)) (τ i)=atRoot (mapTri φ target) (τ i):=by
    rw [map_mulTri,hW,eval_mul (φ d) _ _ _ (ht i),hV,←pow_two,hγ,hs]
    simp [target,mapTri,atRoot,map_mul,map_neg]
    ring
  have HT:D5CayleyDegree.mul d w w=target:=mapTri_injective φ (three_eval_inj _ _ _ h01 h02 h12 _ _ (HE 0) (HE 1) (HE 2))
  have Hv:∀i,atRoot v (τ i)≠0:=by
    intro i h
    exact (pow_ne_zero 2 (hn i)) ((hγ i).symm.trans (by rw [←hV i,h,zero_pow (by decide)]))
  have HN:=D5CayleyGlue.norm_nonzero_of_evals (φ d) τ hinj ht v Hv
  have HNw:D5CayleyDegree.norm d w≠0:=by
    intro h
    have HH:=map_norm φ d w
    rw [h,map_zero,hW] at HH
    exact HN HH.symm
  refine ⟨w,D5CubicAdjActual.quad_unit d w.r w.a w.e (isUnit_iff_ne_zero.mpr HNw),?_⟩
  rw [pow_two,←D5CayleyActual.mk_mul,HT]
  unfold D5CayleyActual.mkTri D5NormCoeffExact.quad target
  congr 1
  simp [map_mul,map_neg]
  ring
#print axioms map_mulTri
#print axioms map_norm
#print axioms actual_quotient_square
end D5RayFullSquareFromFrobenius


