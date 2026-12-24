import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Rat.Cast.Order
namespace AtlasD6DenseSpecialization
open MvPolynomial
theorem int_grid_zero {σ:Type*}(p:MvPolynomial σ ℚ)
 (H:∀ x:σ→ℤ,eval (fun i=>(x i:ℚ)) p=0):p=0 := by
 let A:Set ℚ := Set.range (fun z:ℤ=>(z:ℚ))
 have hi:A.Infinite := Set.infinite_range_of_injective (fun z w h=>Int.cast_inj.mp h)
 apply MvPolynomial.funext_set (fun _=>A) (fun _=>hi)
 intro x hx
 have hm : ∀ i, x i ∈ A:=fun i=>hx i (Set.mem_univ i)
 choose y hy using hm
 have he : (fun i=>(y i:ℚ))=x:=funext hy
 rw [←he,map_zero,H]
theorem guard_grid_zero {σ:Type*}(p guard:MvPolynomial σ ℚ)
 (hg:guard≠0)
 (H:∀ x:σ→ℤ,eval (fun i=>(x i:ℚ)) guard≠0→eval (fun i=>(x i:ℚ)) p=0):p=0 := by
 have hp:guard*p=0:=int_grid_zero _ (by
   intro x
   rw [map_mul]
   by_cases h:eval (fun i=>(x i:ℚ)) guard=0
   · simp [h]
   · simp [H x h])
 exact (mul_eq_zero.mp hp).resolve_left hg
#print axioms guard_grid_zero
#print axioms int_grid_zero
end AtlasD6DenseSpecialization