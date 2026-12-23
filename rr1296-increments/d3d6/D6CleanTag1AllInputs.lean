import D6CleanTag1Unguarded
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
namespace AtlasD6ActualTag1Unguarded
open AtlasD6ActualFinalPoly AtlasD6Tag1Ungarded
theorem tag1_all_inputs (v:Fin 364→ℤ):
 4*(outQ v).2.2.2.1^3-(outQ v).2.2.1^6+(outQ v).2.1^6=(outQ v).1*(outQ v).2.2.2.2 :=by
 let K:=AlgebraicClosure ℚ
 obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq (2:K) (n:=3) (by decide)
 obtain ⟨i,hi⟩:=IsAlgClosed.exists_pow_nat_eq (-1:K) (n:=2) (by decide)
 obtain ⟨w,hw⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot K 3
 exact unguarded_all K (algebraMap ℚ K) u i w hu hi hw.pow_eq_one (hw.ne_one (by decide)) v
#print axioms tag1_all_inputs
end AtlasD6ActualTag1Unguarded