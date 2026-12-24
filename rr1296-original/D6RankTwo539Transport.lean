import D6RankTwo539Kernel
import D6RankTwoKernelTransport
import D6Direct536LCMAll
namespace D6RankTwo539Transport
open D6RankTwoCore D6RankTwo539 D6RankTwo539Kernel D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
theorem source_kernel539_of_cross {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(k r:Nat)(hk:k<24)(hr:r<27)(y:Nat→L)
 (hcross:∀j:Nat,j<51→e.f (D6Direct539Data.lc[k]?.getD 0)*newX e u i k j=
   det e u i*e.f (D6Direct536Data.lc[k]?.getD 0)*y j):
 sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct539Source.sourceRow r j))*y j))=0:=by
 let A:=fun j=>eval6 u i (map6 e (D6Direct539Source.sourceRow r j))
 let a:=e.f (D6Direct539Data.lc[k]?.getD 0)
 let b:=det e u i*e.f (D6Direct536Data.lc[k]?.getD 0)
 change dot (List.range 51) A y=0
 apply D6RankTwoKernelTransport.kernel_of_cross (List.range 51) A (newX e u i k) y a b
 · exact source_updated_kernel e u i hu hi r k hr hk
 · intro j hj;exact hcross j (List.mem_range.mp hj)
 · intro z hz
   have H:(e.f D6Direct536IntegralPivotData.D*det e u i)*(e.f (D6Direct536Data.lc[k]?.getD 0)*z)=0:=by
     unfold b at hz
     grind
   have Hz:=D6RankTwo539Base.field_scale_cancel e u i hu hi _ H
   have hp:=D6Direct536LCMAll.lc_positive k hk
   exact D6DirectNormalizedReferenceField.integer_scale_cancel e _ (by omega) z Hz
#print axioms source_kernel539_of_cross
end D6RankTwo539Transport
