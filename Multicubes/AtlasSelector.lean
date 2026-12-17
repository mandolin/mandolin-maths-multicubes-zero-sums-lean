import Multicubes.AtlasTree
namespace Multicubes

def AtlasNode.select (c : ℤ) (a : AtlasNode) : AtlasNode :=
  ⟨1+c*(a.modulus-1), c*a.h, c*a.s, c*a.z, c*a.q⟩

theorem atlas_select_zero (a : AtlasNode) :
    AtlasNode.select 0 a = AtlasNode.unit := by
  simp [AtlasNode.select, AtlasNode.unit]

theorem atlas_select_one (a : AtlasNode) :
    AtlasNode.select 1 a = a := by
  cases a
  simp [AtlasNode.select]

theorem atlas_unit_join (a : AtlasNode) : AtlasNode.unit.join a = a := by
  cases a
  simp [AtlasNode.join, AtlasNode.unit, atlasQuot, mixedSixQuot]

def bitFactor (b : Bool) (c : ℤ) : ℤ := if b then c else 1-c

def bitValue (b : Bool) : ℤ := if b then 1 else 0

theorem bitFactor_match (b : Bool) : bitFactor b (bitValue b) = 1 := by
  cases b <;> rfl

theorem bitFactor_mismatch (b d : Bool) (h : b ≠ d) :
    bitFactor b (bitValue d) = 0 := by
  cases b <;> cases d <;> simp_all [bitFactor, bitValue]

def selector {k : ℕ} (b : Fin k → Bool) (c : Fin k → ℤ) : ℤ :=
  ∏ i, bitFactor (b i) (c i)

theorem selector_match {k : ℕ} (b : Fin k → Bool) :
    selector b (fun i => bitValue (b i)) = 1 := by
  simp [selector, bitFactor_match]

theorem selector_mismatch {k : ℕ} (b d : Fin k → Bool) (h : b ≠ d) :
    selector b (fun i => bitValue (d i)) = 0 := by
  classical
  have hex : ∃ i, b i ≠ d i := by
    by_contra hn
    push_neg at hn
    exact h (funext hn)
  obtain ⟨i, hi⟩ := hex
  unfold selector
  exact Finset.prod_eq_zero (Finset.mem_univ i) (bitFactor_mismatch _ _ hi)

end Multicubes
