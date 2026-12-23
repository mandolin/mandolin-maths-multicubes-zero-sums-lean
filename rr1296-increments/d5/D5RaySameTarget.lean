import D5RayResidue
namespace D5RaySameTarget
open D5RaySigned D5RayOrbit D5RayResidue
variable {K:Type*}[Field K]
variable (p:Nat)[ExpChar K p]
variable (F:Fin 3→Type*) [∀i, Field (F i)] [∀i,Fintype (F i)]

/-- Same signed Frobenius element, same three target values, and all
    specified original residue fields simultaneously, not three
    independently selected Frobenius elements. Nonzero targets give
    square roots that are units in each residue field. -/
theorem admissible_all_orbit_unit_squares
    (a b:Fin 3→K)(g:G)(hg:admissible g)(hb:∀i,b i^2=a i)
    (h:∀i,frobenius K p (b i)=signedValue b (pos g i) (sign g i))
    (φ:∀i,F i→+*K)(a0:∀i,F i)
    (hcard:∀i,Fintype.card (F i)=p^(orbitLen g i))
    (ha:∀i,φ i (a0 i)=a i)(hn:∀i,a0 i≠0):
    ∃y:∀i,F i,∀i,y i≠0 ∧ y i^2=a0 i := by
  classical
  have H:∀i,∃ y:F i,y^2=a0 i := fun i=>
    admissible_square_in_original_field p a b g hg hb h i (φ i) (a0 i) (hcard i) (ha i)
  let y:∀i,F i := fun i=>Classical.choose (H i)
  have hy:∀i,y i^2=a0 i := fun i=>Classical.choose_spec (H i)
  refine ⟨y,fun i=>⟨?_,hy i⟩⟩
  intro hz
  exact hn i (by rw [←hy i,hz]; simp)

#print axioms admissible_all_orbit_unit_squares
end D5RaySameTarget
