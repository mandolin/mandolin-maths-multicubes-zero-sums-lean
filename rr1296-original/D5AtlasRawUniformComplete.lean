import D5AtlasRawSeedGuardComplete
import D5AtlasRawLocalRecLaw
namespace D5AtlasRawUniformComplete
open D5AtlasRawUniformS0 D5AtlasRawSmallCompact D5AtlasRawSeedGuardComplete D5AtlasRawLocalRecLaw
open D5AtlasRawInitialActual D5ActualAllPlaces
variable {p:ℕ}[Fact p.Prime]
theorem primitive_nonzero (P:Fin 5→ℤ_[p])(hp:P∈targets (p:=p)):
    ∃ i,(P i:ℚ_[p])≠0:=by
  obtain ⟨i,hi⟩:=hp.2
  refine ⟨i,?_⟩
  intro E
  have H:P i=0:=PadicInt.coe_eq_zero.mp E
  rw [H,norm_zero] at hi
  norm_num at hi
/-- Every primitive local target, including p2/3, has nonzero actual seed guard. -/
theorem actual_guard (P:Fin 5→ℤ_[p])(hp:P∈targets (p:=p)):
    D5AtlasRawGuardGrid.guardPoly (fun i=>(P i:ℚ_[p]))≠0:=
  guard_nonzero _ (primitive_nonzero P hp) (target_zero P hp)

/-- Only the standard external finite local norm-index theorem remains at p2/3. -/
theorem uniform_of_index (law:p=2∨p=3→IndexLaw p):
    ∃ N:ℕ,∀ P∈targets (p:=p),good P N:=by
  apply uniform_actual
  · intro P hp
    exact actual_guard P hp
  · intro h
    exact localRec_of_index p (law h)
theorem uniform_large (hp:5≤p):∃ N:ℕ,∀ P∈targets (p:=p),good P N:=by
  apply uniform_of_index
  omega
#print axioms primitive_nonzero
#print axioms actual_guard
#print axioms uniform_of_index
#print axioms uniform_large
end D5AtlasRawUniformComplete



