import D5RamifiedCompanion
namespace D5CompFieldMap
open Polynomial D5CubicLinearSplit
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]
noncomputable def compFieldMap (α:ZP):AdjoinRoot (compQ α)→+*AdjoinRoot (compQ (α:KP)):=
  AdjoinRoot.map PadicInt.Coe.ringHom (compQ α) (compQ (α:KP)) (by
    rw [show (compQ α).map PadicInt.Coe.ringHom=compQ (α:KP) by simp [compQ] <;> rfl])
theorem compFieldMap_mk (α:ZP)(q:Polynomial ZP):
    compFieldMap α (AdjoinRoot.mk (compQ α) q)=AdjoinRoot.mk (compQ (α:KP)) (q.map PadicInt.Coe.ringHom):=by
  unfold compFieldMap AdjoinRoot.map
  rw [AdjoinRoot.lift_mk,←Polynomial.eval₂_map]
  change (q.map PadicInt.Coe.ringHom).eval₂ (AdjoinRoot.of _) (AdjoinRoot.root _)=_
  rw [←AdjoinRoot.algebraMap_eq,←aeval_def,AdjoinRoot.aeval_eq]
#print axioms compFieldMap
#print axioms compFieldMap_mk
end D5CompFieldMap

