import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring
open Matrix
namespace D6PhysicalAdjScale
variable {R V : Type*} [CommRing R] [Fintype V] [DecidableEq V]
theorem adjmv_scale (M : Matrix V V R) (v : V→R) (a b : R) :
    (a•M).adjugate *ᵥ (b•v) =
      (a^(Fintype.card V-1)*b)•(M.adjugate *ᵥ v) := by
  rw [Matrix.adjugate_smul,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul]
theorem adjmv_scale_entries (M : Matrix V V R) (v : V→R) (a b : R) (i : V) :
    ((a•M).adjugate *ᵥ (b•v)) i =
      (a^(Fintype.card V-1)*b)*(M.adjugate *ᵥ v) i :=
  congrFun (adjmv_scale M v a b) i
#print axioms adjmv_scale
end D6PhysicalAdjScale

