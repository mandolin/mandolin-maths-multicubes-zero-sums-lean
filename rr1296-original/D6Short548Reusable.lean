import D6Short548Normalized
import D6RankListInverseCore
namespace D6Short548Reusable
open D6Short548Anchor D6Short548Coeff D6Short548Small D6Short548Cancel D6RankListShortCore D6RankListInverseCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
def CBunit (_ _:Nat):K:=1
theorem small_right_unit (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈S)(hc:c∈S):
 dot S (smallB (List.range 24) (oldC e u i) (V e u i) (d0 e u i) r) (fun j=>CBunit j c)=D6Short548Anchor.ev e u i B*δ r c:=by
 have R:r=10:=by simpa [S] using hr
 have C:c=10:=by simpa [S] using hc
 subst r;subst c
 unfold dot S CBunit
 simp only [List.map_cons,List.map_nil,sumR]
 rw [B_eval e u i hu hi]
 unfold δ;simp;grind
def reusableC (e:Emb Int K)(u i:K)(r c:Nat):K:=
 newInv (List.range 24) S (oldC e u i) (V e u i) CBunit (D6Short548Anchor.ev e u i B) r c
def reusableD (e:Emb Int K)(u i:K):K:=d0 e u i*D6Short548Anchor.ev e u i B
theorem reusable_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<24)(hc:c<24):
 dot (List.range 24) (newA e u i r) (fun j=>reusableC e u i j c)=reusableD e u i*δ r c:=by
 have H:=newInv_right (List.range 24) S (by decide) (oldA e u i) (oldC e u i) (V e u i) CBunit (d0 e u i) (D6Short548Anchor.ev e u i B)
   (by
     intro p hp
     have E:p=10:=by simpa [S] using hp
     exact List.mem_range.mpr (by omega))
   (fun r hr c hc=>old_right e u i hu hi r c hr hc) (fun r hr c hc=>small_right_unit e u i hu hi r c hr hc)
   r c (List.mem_range.mpr hr) (List.mem_range.mpr hc)
 unfold reusableC reusableD
 rw [←H]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact actual_update e u i r j hr (by have H:=List.mem_range.mp hj;omega)
 · intro j hj;rfl
theorem reusable_left {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<24)(hc:c<24):
 dot (List.range 24) (reusableC e u i r) (fun j=>newA e u i j c)=reusableD e u i*δ r c:=by
 apply inverse_left_of_unique (List.range 24) List.nodup_range (newA e u i) (reusableC e u i) (reusableD e u i)
   (fun a ha b hb=>reusable_right e u i hu hi a b (List.mem_range.mp ha) (List.mem_range.mp hb))
 · intro Z h a ha;exact actual_new_cancel e u i hu hi Z h a (List.mem_range.mp ha)
 · exact List.mem_range.mpr hr
 · exact List.mem_range.mpr hc
theorem reusable_scale_cancel {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(z:L)(hz:reusableD e u i*z=0):z=0:=by
 unfold reusableD at hz
 have H:d0 e u i*(D6Short548Anchor.ev e u i B*z)=0:=by grind
 have E:e.f D6Short547ReusableCoeff.reusableDI=d0 e u i:=D6Short547ReusableCoeff.reusableDI_eval e
 rw [←E] at H
 have P:=D6DirectNormalizedReferenceField.integer_scale_cancel e D6Short547ReusableCoeff.reusableDI (by decide) _ H
 have N:=norm_eval e u i hu hi
 have Q:e.f normInt*z=0:=by rw [←N];grind
 exact D6DirectNormalizedReferenceField.integer_scale_cancel e normInt norm_nonzero _ Q
#print axioms small_right_unit
#print axioms reusable_right
#print axioms reusable_left
#print axioms reusable_scale_cancel
end D6Short548Reusable
