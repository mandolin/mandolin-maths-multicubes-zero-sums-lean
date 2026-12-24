import D6RankFour540Kernel
import D6RankTwoKernelTransport
namespace D6RankFour540Transport
open D6RankFour540Kernel D6RankFour540 D6RankFour540Base D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem oldLC_nonzero (k:Fin 24):D6Direct522Data.lc[k.val]?.getD 0≠0:=by revert k;decide +kernel
theorem source_kernel540_of_cross {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(k r:Nat)(hk:k<24)(hr:r<18)(Y:Nat→L)
 (hcross:∀j:Nat,j<42→e.f (D6Direct540Data.lc[k]?.getD 0)*X2 e u i k j=
   (det1 e u i*detNext e u i)*e.f (D6Direct522Data.lc[k]?.getD 0)*Y j):
 sumR ((List.range 42).map (fun j=>eval6 u i (map6 e (D6Direct540Source.sourceRow r j))*Y j))=0:=by
 let A:=fun j=>eval6 u i (map6 e (D6Direct540Source.sourceRow r j))
 let a:=e.f (D6Direct540Data.lc[k]?.getD 0)
 let b:=(det1 e u i*detNext e u i)*e.f (D6Direct522Data.lc[k]?.getD 0)
 change dot (List.range 42) A Y=0
 apply D6RankTwoKernelTransport.kernel_of_cross (List.range 42) A (X2 e u i k) Y a b
 · exact source_second_kernel e u i hu hi r k hr hk
 · intro j hj;exact hcross j (List.mem_range.mp hj)
 · intro z hz
   have E:scale e u i*(e.f (D6Direct522Data.lc[k]?.getD 0)*z)=0:=by
     unfold b at hz
     rw [scale_product]
     grind
   have H:=field_scale_cancel e u i hu hi _ E
   exact D6DirectNormalizedReferenceField.integer_scale_cancel e _ (oldLC_nonzero ⟨k,hk⟩) z H
#print axioms oldLC_nonzero
#print axioms source_kernel540_of_cross
end D6RankFour540Transport
