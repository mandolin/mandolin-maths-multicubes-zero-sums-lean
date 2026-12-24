import D5RayResidue
import D5TriRootEval
import Mathlib.Data.ZMod.Basic
namespace D5RayFrobeniusCoherent
open D5RaySigned D5RayOrbit D5CayleyDegree D5TriRootEval
set_option maxHeartbeats 10000000
theorem sign_gauge : ∀g:G, admissible g → ∃e:Fin 3→Bool,∀i,e (pos g i)=Bool.xor (e i) (sign g i) := by decide
theorem pos_surj : ∀g:G,∀i:Fin 3,∃j:Fin 3,pos g j=i := by decide
variable {F K:Type*}[Field F][Field K]
def mapTri (f:F→+*K)(v:Tri F):Tri K:=⟨f v.r,f v.a,f v.e⟩
theorem map_atRoot (f:F→+*K)(v:Tri F)(x:F):atRoot (mapTri f v) (f x)=f (atRoot v x):=by simp [mapTri,atRoot,map_add,map_mul,map_pow]
theorem mapTri_injective (f:F→+*K):Function.Injective (mapTri f):=by
  intro a b h
  cases a
  cases b
  simp only [mapTri,Tri.mk.injEq] at h ⊢
  exact ⟨f.injective h.1,f.injective h.2.1,f.injective h.2.2⟩
variable (p:ℕ)[ExpChar K p]
theorem coherent (ρ:Fin 3→K)(g:G)(hg:admissible g)
    (H:∀i,frobenius K p (ρ i)=signedValue ρ (pos g i) (sign g i)):
    ∃γ:Fin 3→K,(∀i,γ i^2=ρ i^2) ∧ (∀i,frobenius K p (γ i)=γ (pos g i)) := by
  obtain ⟨e,he⟩:=sign_gauge g hg
  refine ⟨fun i=>signedValue ρ i (e i),?_,?_⟩
  · intro i
    cases h:e i <;> simp [signedValue,h]
  · intro i
    change frobenius K p (signedValue ρ i (e i))=signedValue ρ (pos g i) (e (pos g i))
    rw [he i]
    cases h:e i <;> cases hs:sign g i <;> simp [signedValue,h,hs,H i]
theorem coherent_interpolation (τ γ:Fin 3→K)(hinj:Function.Injective τ)(g:G)
    (Ht:∀i,frobenius K p (τ i)=τ (pos g i))
    (Hg:∀i,frobenius K p (γ i)=γ (pos g i)):
    ∃v:Tri K,(∀i,atRoot v (τ i)=γ i) ∧ mapTri (frobenius K p) v=v := by
  have h01:τ 0≠τ 1:=fun h=>(by decide:(0:Fin 3)≠1) (hinj h)
  have h02:τ 0≠τ 2:=fun h=>(by decide:(0:Fin 3)≠2) (hinj h)
  have h12:τ 1≠τ 2:=fun h=>(by decide:(1:Fin 3)≠2) (hinj h)
  obtain ⟨v,H0,H1,H2⟩:=interpolate (τ 0) (τ 1) (τ 2) (γ 0) (γ 1) (γ 2) h01 h02 h12
  have Hv:∀i,atRoot v (τ i)=γ i:=by intro i; fin_cases i <;> assumption
  have HA:∀j,atRoot (mapTri (frobenius K p) v) (τ j)=atRoot v (τ j):=by
    intro j
    obtain ⟨i,hi⟩:=pos_surj g j
    calc
      _=frobenius K p (atRoot v (τ i)):=by rw [←map_atRoot, Ht i, hi]
      _=γ j:=by rw [Hv,Hg,hi]
      _=_:=(Hv j).symm
  exact ⟨v,Hv,three_eval_inj _ _ _ h01 h02 h12 _ _ (HA 0) (HA 1) (HA 2)⟩
variable [Fintype F]
theorem descendTri (φ:F→+*K)(hcard:Fintype.card F=p)(v:Tri K)(H:mapTri (frobenius K p) v=v):
    ∃w:Tri F,mapTri φ w=v:=by
  have Hr: v.r^p=v.r:=by simpa [mapTri,frobenius_def] using congrArg Tri.r H
  have Ha: v.a^p=v.a:=by simpa [mapTri,frobenius_def] using congrArg Tri.a H
  have He: v.e^p=v.e:=by simpa [mapTri,frobenius_def] using congrArg Tri.e H
  obtain ⟨r,hr⟩:=D5RayResidue.finite_pow_fixed_descends φ v.r (by rw [hcard]; exact Hr)
  obtain ⟨a,ha⟩:=D5RayResidue.finite_pow_fixed_descends φ v.a (by rw [hcard]; exact Ha)
  obtain ⟨e,he⟩:=D5RayResidue.finite_pow_fixed_descends φ v.e (by rw [hcard]; exact He)
  refine ⟨⟨r,a,e⟩,?_⟩
  cases v
  simp_all [mapTri]
#print axioms sign_gauge
#print axioms pos_surj
#print axioms map_atRoot
#print axioms mapTri_injective
#print axioms coherent
#print axioms coherent_interpolation
#print axioms descendTri
end D5RayFrobeniusCoherent

