import Multicubes.AtlasSelector
namespace Multicubes

theorem atlas_fold_units (xs : List AtlasNode) (a : AtlasNode)
    (h : ∀ b ∈ xs, b = AtlasNode.unit) :
    xs.foldl AtlasNode.join a = a := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    simp only [List.foldl_cons, hb, atlas_join_unit]
    exact ih a (fun c hc => h c (by simp [hc]))

theorem atlas_isolate (before after : List AtlasNode) (a : AtlasNode)
    (hb : ∀ b ∈ before, b = AtlasNode.unit)
    (ha : ∀ b ∈ after, b = AtlasNode.unit) :
    (before ++ a :: after).foldl AtlasNode.join AtlasNode.unit = a := by
  rw [List.foldl_append, atlas_fold_units before AtlasNode.unit hb]
  simp only [List.foldl_cons, atlas_unit_join]
  exact atlas_fold_units after a ha

end Multicubes
