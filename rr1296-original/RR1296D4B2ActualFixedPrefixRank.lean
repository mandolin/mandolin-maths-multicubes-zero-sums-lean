import RR1296D4B2ActualGaussianExhaustion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace RR1296D4B2ActualFixedPrefixRank
open Matrix RR1296D4B2ActualGaussianTrace RR1296D4B2ActualGaussianExhaustion
variable {K:Type*}[Field K]{f n:Nat}
set_option maxHeartbeats 1000000
def fixedPrefix (C:Matrix (Fin (f+n)) (Fin (f+n)) K):Matrix (Fin f) (Fin (f+n)) K:=fun r j=>C (r.castAdd n) j
lemma full_leading_fixed_prefix_surjective (C:Matrix (Fin (f+n)) (Fin (f+n)) K)(hC:C.det≠0):
 Function.Surjective (fun x=>fixedPrefix C*ᵥx):=by
 intro y
 let Y:Fin (f+n)→K:=fun r=>if h:r.val<f then y ⟨r.val,h⟩ else 0
 let x:=C⁻¹*ᵥY
 have H:C*ᵥx=Y:=by
  dsimp [x]
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC),Matrix.one_mulVec]
 refine ⟨x,?_⟩
 funext r
 have Hr:=congrFun H (r.castAdd n)
 simpa [fixedPrefix,Matrix.mulVec,dotProduct,Y] using Hr
lemma source_scan_exhaustion (C:Matrix (Fin (f+n)) (Fin (f+n)) K)(hC:C.det≠0)
 (R:Matrix (Fin f) (Fin (f+n)) K)(piv:List (Fin (f+n)))(h:Trace (fixedPrefix C) R piv)
 (hbound:piv.length≤f)(hexhaust:∀r:Fin f,piv.length≤r.val→∀j,R r j=0):piv.length=f:=by
 by_contra H
 have lt:piv.length<f:=by omega
 let r:Fin f:=⟨piv.length,lt⟩
 exact no_unfilled_zero_row (fixedPrefix C) R piv h (full_leading_fixed_prefix_surjective C hC) r (hexhaust r (by rfl))
#print axioms full_leading_fixed_prefix_surjective
#print axioms source_scan_exhaustion
end RR1296D4B2ActualFixedPrefixRank
