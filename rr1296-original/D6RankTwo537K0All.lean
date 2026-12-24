import D6RankTwo537K0Block0
import D6RankTwo537K0Block1
import D6RankTwo537K0Block2
namespace D6RankTwo537K0All
open D6RankTwo537Coeff D6RankTwo537Kernel D6RankTwo537Normalized D6RankTwoKernelTransport D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum
theorem coeff_cross0 (j:Nat)(hj:j<51):crossI 0 j:=by
 by_cases h:j<17
 · exact D6RankTwo537K0Block0.cross0 j (by omega) h
 · by_cases h':j<34
   · exact D6RankTwo537K0Block1.cross1 j (by omega) h'
   · exact D6RankTwo537K0Block2.cross2 j (by omega) hj
theorem actual_short_kernel0 {K:Type}[Lean.Grind.Field K](e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r:Nat)(hr:r<27):
 sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*physical e u i 0 j))=0:=by
 apply source_kernel537_of_cross e u i hu hi 0 r (by decide) hr
 intro j hj
 exact eval_cross e u i hu hi 0 j (coeff_cross0 j hj)
#print axioms coeff_cross0
#print axioms actual_short_kernel0
end D6RankTwo537K0All
