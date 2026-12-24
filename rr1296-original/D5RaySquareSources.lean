import D5RayToOrdered
import D5RayActualOrderedTest
namespace D5RaySquareSources
open Polynomial D5ResidueCubic D5FactorUnitBridge D5RayToOrdered D5RayActualOrderedTest
variable {p:ℕ}[Fact p.Prime]

/-- True full quotient square from one selected ray Frobenius
    restricts to every actual factor in OrderedTest. -/
theorem full_ray_to_test (c σ:ZMod p)
    (H:∃ a:AdjoinRoot (cub (-1/4:ZMod p)),IsUnit a∧
      a^2=AdjoinRoot.mk (cub (-1/4:ZMod p)) (C c*(C σ-X))):RaySquare c σ:=by
  obtain ⟨a,ha,hEq⟩:=H
  intro f hf hm hdiv hu
  let F:=factorMap (cub (-1/4:ZMod p)) f hdiv
  refine ⟨F a,ha.map F,?_⟩
  rw [←map_pow,hEq,factorMap_mk]

/-- The D-root case ratio is −1 in either actual primitive scale;
    explicit square identity supplies exactly the local test. -/
theorem D2_ray_square (h3:(3:ZMod p)≠0)(h4:(4:ZMod p)≠0):
    RaySquare (-4/3:ZMod p) (-1):=by
  intro f hf hm hdiv hu
  exact squared_unit f hf _ (D2_factor_square f hf hdiv h3 h4) hu
#print axioms full_ray_to_test
#print axioms D2_ray_square
end D5RaySquareSources
