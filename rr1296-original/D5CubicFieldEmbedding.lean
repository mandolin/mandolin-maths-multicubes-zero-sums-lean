import D5NearOneCubic
namespace D5CubicFieldEmbedding
open Polynomial D5NormCoeffExact
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]
noncomputable def cubicFieldMap (d:ZP):AdjoinRoot (cubicP d)→+*AdjoinRoot (cubicP (d:KP)):=
  AdjoinRoot.map PadicInt.Coe.ringHom (cubicP d) (cubicP (d:KP)) (by
    rw [show (cubicP d).map PadicInt.Coe.ringHom=cubicP (d:KP) by simp [cubicP] <;> rfl])
theorem cubicFieldMap_of (d a:ZP):
    cubicFieldMap d (AdjoinRoot.of (cubicP d) a)=AdjoinRoot.of (cubicP (d:KP)) (a:KP):=by
  unfold cubicFieldMap
  simp [AdjoinRoot.map] <;> rfl
theorem cubicFieldMap_root (d:ZP):
    cubicFieldMap d (AdjoinRoot.root (cubicP d))=AdjoinRoot.root (cubicP (d:KP)):=by
  unfold cubicFieldMap
  simp [AdjoinRoot.map] <;> rfl
#print axioms cubicFieldMap
#print axioms cubicFieldMap_of
#print axioms cubicFieldMap_root
end D5CubicFieldEmbedding

