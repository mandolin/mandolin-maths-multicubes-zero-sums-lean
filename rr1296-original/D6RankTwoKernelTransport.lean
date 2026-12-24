import D6RankTwo537Kernel
import D6Direct536LCMAll
namespace D6RankTwoKernelTransport
open D6RankTwoCore D6RankTwo537 D6RankTwo537Kernel D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
theorem kernel_of_cross (js:List Nat)(A x y:Nat→K)(a b:K)
 (hx:dot js A x=0)(hcross:∀j∈js,a*x j=b*y j)(hcancel:∀z:K,b*z=0→z=0):
 dot js A y=0:=by
 apply hcancel
 have E:dot js A (fun j=>a*x j)=dot js A (fun j=>b*y j):=by
   apply dot_congr js _ _ _ _
   · intro j hj;rfl
   · intro j hj;exact hcross j hj
 rw [dot_scale_right,dot_scale_right,hx] at E
 grind
theorem source_kernel537_of_cross {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(k r:Nat)(hk:k<24)(hr:r<27)(y:Nat→L)
 (hcross:∀j:Nat,j<51→e.f (D6Direct537Data.lc[k]?.getD 0)*newX e u i k j=
   det e u i*e.f (D6Direct536Data.lc[k]?.getD 0)*y j):
 sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*y j))=0:=by
 let A:=fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))
 let a:=e.f (D6Direct537Data.lc[k]?.getD 0)
 let b:=det e u i*e.f (D6Direct536Data.lc[k]?.getD 0)
 change dot (List.range 51) A y=0
 apply kernel_of_cross (List.range 51) A (newX e u i k) y a b
 · exact source_updated_kernel e u i hu hi r k hr hk
 · intro j hj;exact hcross j (List.mem_range.mp hj)
 · intro z hz
   have H:(e.f D6Direct536IntegralPivotData.D*det e u i)*(e.f (D6Direct536Data.lc[k]?.getD 0)*z)=0:=by
     unfold b at hz
     grind
   have Hz:=D6RankTwo537Normalized.field_scale_cancel e u i hu hi _ H
   have hp:=D6Direct536LCMAll.lc_positive k hk
   exact D6DirectNormalizedReferenceField.integer_scale_cancel e _ (by omega) z Hz
#print axioms kernel_of_cross
#print axioms source_kernel537_of_cross
end D6RankTwoKernelTransport
