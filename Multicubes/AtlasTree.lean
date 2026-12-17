import Multicubes.AtlasComposition

namespace Multicubes

structure AtlasNode where
  modulus : ℤ
  h : ℤ
  s : ℤ
  z : ℤ
  q : ℤ

def AtlasNode.Valid (a : AtlasNode) : Prop :=
  atlasD a.modulus a.h a.s a.z a.q = 0

def AtlasNode.join (a b : AtlasNode) : AtlasNode :=
  ⟨a.modulus*b.modulus, b.modulus*a.h+a.modulus*b.h,
    b.modulus*a.s+a.modulus*b.s,
    b.modulus^2*a.z+a.modulus^2*b.z,
    atlasQuot a.modulus a.h a.s a.z a.q b.modulus b.h b.s b.z b.q⟩

def AtlasNode.unit : AtlasNode := ⟨1,0,0,0,0⟩

theorem atlas_unit_valid : AtlasNode.unit.Valid := by
  norm_num [AtlasNode.Valid, AtlasNode.unit, atlasD]

theorem atlas_join_valid (a b : AtlasNode) (ha : a.Valid) (hb : b.Valid) :
    (a.join b).Valid := by
  exact atlas_compose_zero _ _ _ _ _ _ _ _ _ _ ha hb

theorem atlas_join_unit (a : AtlasNode) : a.join AtlasNode.unit = a := by
  cases a
  simp [AtlasNode.join, AtlasNode.unit, atlasQuot, mixedSixQuot]

theorem atlas_fold_valid (xs : List AtlasNode) (a : AtlasNode)
    (ha : a.Valid) (hx : ∀ b ∈ xs, AtlasNode.Valid b) :
    (xs.foldl AtlasNode.join a).Valid := by
  induction xs generalizing a with
  | nil => exact ha
  | cons b bs ih =>
    apply ih (a.join b)
    · exact atlas_join_valid a b ha (hx b (by simp))
    · intro c hc
      exact hx c (by simp [hc])

theorem atlas_fold_unit_valid (xs : List AtlasNode)
    (hx : ∀ b ∈ xs, AtlasNode.Valid b) :
    (xs.foldl AtlasNode.join AtlasNode.unit).Valid :=
  atlas_fold_valid xs AtlasNode.unit atlas_unit_valid hx

end Multicubes
