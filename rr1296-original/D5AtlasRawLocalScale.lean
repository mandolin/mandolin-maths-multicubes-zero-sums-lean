import D5AtlasRawSmallCompact
import D5RayFirstAllLocal
namespace D5AtlasRawLocalScale
variable {p:ℕ}[Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "Z" => ℤ_[p]
/-- Local normalization is only a witness for local choice, and
    keeps one common exact nonzero scalar; it is NOT division in
    the actual integer construction. -/
theorem local_scale {n:ℕ}(P:Fin n→K)(hP:∃ i,P i≠0):
    ∃ g:K,g≠0∧∃ Q:Fin n→Z,(∃ i,Q i=1)∧∀ i,P i=g*(Q i:K):=by
  classical
  obtain ⟨j,hj⟩:=hP
  obtain ⟨i,_,Hi⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin n)) (fun i=>‖P i‖) ⟨j,Finset.mem_univ _⟩
  have hG:P i≠0:=by
    intro E
    have H:=Hi j (Finset.mem_univ j)
    rw [E,norm_zero] at H
    exact hj (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))
  let Q:Fin n→Z:=fun k=>⟨P k/P i,by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hG)).2 (Hi k (Finset.mem_univ k))⟩
  refine ⟨P i,hG,Q,⟨i,?_⟩,?_⟩
  · apply Subtype.ext
    change P i/P i=1
    exact div_self hG
  · intro k
    change P k=P i*(P k/P i)
    rw [mul_comm,div_mul_cancel₀ _ hG]
theorem primitive_unit (P:Fin 5→Z):D5AtlasRawSmallCompact.primitive P↔∃ i,IsUnit (P i):=by
  simp only [D5AtlasRawSmallCompact.primitive,PadicInt.isUnit_iff]
#print axioms local_scale
#print axioms primitive_unit
end D5AtlasRawLocalScale

