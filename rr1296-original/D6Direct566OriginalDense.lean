import D6Direct566SupportBlock0
import D6Direct566SupportBlock1
import D6Direct566SupportBlock2
import D6Direct566SupportBlock3
import D6Direct566SupportBlock4
import D6Direct566SupportBlock5
import D6Direct566SupportBlock6
import D6DirectOriginalDenseCore
import D6Direct566IntegralPivotAll
import D6Direct566SourceAll
namespace D6Direct566OriginalDense
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3SparseDenseLookup D6DirectOriginalDenseCore RR1296D3DenseCancellation
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
 RR1296Portable.finForallDecidable n p d
theorem support_left (r:Fin 33):supportOK 33 (D6Direct566IntegralPivotData.CRow r.val):=by
 have H:r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨ r.val=5 ∨ r.val=6 ∨ r.val=7 ∨ r.val=8 ∨ r.val=9 ∨ r.val=10 ∨ r.val=11 ∨ r.val=12 ∨ r.val=13 ∨ r.val=14 ∨ r.val=15 ∨ r.val=16 ∨ r.val=17 ∨ r.val=18 ∨ r.val=19 ∨ r.val=20 ∨ r.val=21 ∨ r.val=22 ∨ r.val=23 ∨ r.val=24 ∨ r.val=25 ∨ r.val=26 ∨ r.val=27 ∨ r.val=28 ∨ r.val=29 ∨ r.val=30 ∨ r.val=31 ∨ r.val=32:=by omega
 rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h];exact D6Direct566Supports.left0
 · rw [h];exact D6Direct566Supports.left1
 · rw [h];exact D6Direct566Supports.left2
 · rw [h];exact D6Direct566Supports.left3
 · rw [h];exact D6Direct566Supports.left4
 · rw [h];exact D6Direct566Supports.left5
 · rw [h];exact D6Direct566Supports.left6
 · rw [h];exact D6Direct566Supports.left7
 · rw [h];exact D6Direct566Supports.left8
 · rw [h];exact D6Direct566Supports.left9
 · rw [h];exact D6Direct566Supports.left10
 · rw [h];exact D6Direct566Supports.left11
 · rw [h];exact D6Direct566Supports.left12
 · rw [h];exact D6Direct566Supports.left13
 · rw [h];exact D6Direct566Supports.left14
 · rw [h];exact D6Direct566Supports.left15
 · rw [h];exact D6Direct566Supports.left16
 · rw [h];exact D6Direct566Supports.left17
 · rw [h];exact D6Direct566Supports.left18
 · rw [h];exact D6Direct566Supports.left19
 · rw [h];exact D6Direct566Supports.left20
 · rw [h];exact D6Direct566Supports.left21
 · rw [h];exact D6Direct566Supports.left22
 · rw [h];exact D6Direct566Supports.left23
 · rw [h];exact D6Direct566Supports.left24
 · rw [h];exact D6Direct566Supports.left25
 · rw [h];exact D6Direct566Supports.left26
 · rw [h];exact D6Direct566Supports.left27
 · rw [h];exact D6Direct566Supports.left28
 · rw [h];exact D6Direct566Supports.left29
 · rw [h];exact D6Direct566Supports.left30
 · rw [h];exact D6Direct566Supports.left31
 · rw [h];exact D6Direct566Supports.left32
theorem support_right (r:Fin 33):supportOK 33 ((D6Direct566IntegralPivotData.ARow r.val).filter (fun z=>decide (z.1<33))):=by
 have H:r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨ r.val=5 ∨ r.val=6 ∨ r.val=7 ∨ r.val=8 ∨ r.val=9 ∨ r.val=10 ∨ r.val=11 ∨ r.val=12 ∨ r.val=13 ∨ r.val=14 ∨ r.val=15 ∨ r.val=16 ∨ r.val=17 ∨ r.val=18 ∨ r.val=19 ∨ r.val=20 ∨ r.val=21 ∨ r.val=22 ∨ r.val=23 ∨ r.val=24 ∨ r.val=25 ∨ r.val=26 ∨ r.val=27 ∨ r.val=28 ∨ r.val=29 ∨ r.val=30 ∨ r.val=31 ∨ r.val=32:=by omega
 rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h];exact D6Direct566Supports.right0
 · rw [h];exact D6Direct566Supports.right1
 · rw [h];exact D6Direct566Supports.right2
 · rw [h];exact D6Direct566Supports.right3
 · rw [h];exact D6Direct566Supports.right4
 · rw [h];exact D6Direct566Supports.right5
 · rw [h];exact D6Direct566Supports.right6
 · rw [h];exact D6Direct566Supports.right7
 · rw [h];exact D6Direct566Supports.right8
 · rw [h];exact D6Direct566Supports.right9
 · rw [h];exact D6Direct566Supports.right10
 · rw [h];exact D6Direct566Supports.right11
 · rw [h];exact D6Direct566Supports.right12
 · rw [h];exact D6Direct566Supports.right13
 · rw [h];exact D6Direct566Supports.right14
 · rw [h];exact D6Direct566Supports.right15
 · rw [h];exact D6Direct566Supports.right16
 · rw [h];exact D6Direct566Supports.right17
 · rw [h];exact D6Direct566Supports.right18
 · rw [h];exact D6Direct566Supports.right19
 · rw [h];exact D6Direct566Supports.right20
 · rw [h];exact D6Direct566Supports.right21
 · rw [h];exact D6Direct566Supports.right22
 · rw [h];exact D6Direct566Supports.right23
 · rw [h];exact D6Direct566Supports.right24
 · rw [h];exact D6Direct566Supports.right25
 · rw [h];exact D6Direct566Supports.right26
 · rw [h];exact D6Direct566Supports.right27
 · rw [h];exact D6Direct566Supports.right28
 · rw [h];exact D6Direct566Supports.right29
 · rw [h];exact D6Direct566Supports.right30
 · rw [h];exact D6Direct566Supports.right31
 · rw [h];exact D6Direct566Supports.right32
theorem rowAt_source (r j:Nat)(hr:r<33)(hj:j<57):
 D6Direct566Data.rowAt r j=D6Direct566Source.sourceRow r j:=by
 exact D6Direct566SourceAll.rowAt_source r j hr hj
theorem pivot_source (r j:Nat)(hr:r<33)(hj:j<33):
 D6Direct566IntegralPivotData.A r j=D6Direct566Source.sourceRow r j:=by
 rw [D6Direct566IntegralPivotData.A_eq r j hr]
 exact rowAt_source r j hr (by omega)
variable {K:Type}[Lean.Grind.CommRing K]
theorem dense_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<33)(hc:c<33):
 sumR ((List.range 33).map (fun j=>eval6 u i (map6 e (D6Direct566IntegralPivotData.C r j))*
    e.f (D6Direct566IntegralPivotData.oneScale j)*eval6 u i (map6 e (D6Direct566IntegralPivotData.A j c)))) =
 if r=c then e.f D6Direct566IntegralPivotData.D else 0 := by
 have Q:= D6Direct566IntegralPivotAll.eval_left e u i hu hi r c hr hc
 have hs:=support_left ⟨r,hr⟩
 rw [scalarRow_lookup_dense _ (List.range 33) _ _ _ _ _ List.nodup_range hs.1 (support_inside _ _ hs)] at Q
 exact Q
theorem dense_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<33)(hc:c<33):
 sumR ((List.range 33).map (fun j=>eval6 u i (map6 e (D6Direct566IntegralPivotData.A r j))*
    e.f (D6Direct566IntegralPivotData.oneScale j)*eval6 u i (map6 e (D6Direct566IntegralPivotData.C j c)))) =
 if r=c then e.f D6Direct566IntegralPivotData.D else 0 := by
 have Q:= D6Direct566IntegralPivotAll.eval_right e u i hu hi r c hr hc
 have hs:=support_right ⟨r,hr⟩
 rw [scalarRow_lookup_dense _ (List.range 33) _ _ _ _ _ List.nodup_range hs.1 (support_inside _ _ hs)] at Q
 have H : ((List.range 33).map (fun j=>eval6 u i (map6 e (D6Direct522Data.lookup j
    ((D6Direct566IntegralPivotData.ARow r).filter (fun z=>decide (z.1<33)))))*e.f (D6Direct566IntegralPivotData.oneScale j)*
      eval6 u i (map6 e (D6Direct566IntegralPivotData.C j c)))) =
    ((List.range 33).map (fun j=>eval6 u i (map6 e (D6Direct566IntegralPivotData.A r j))*e.f (D6Direct566IntegralPivotData.oneScale j)*
      eval6 u i (map6 e (D6Direct566IntegralPivotData.C j c)))) := by
   apply List.map_congr_left
   intro j hj
   rw [RR1296D3ActualPivotDense.lookup_filter_lt _ 33 j (List.mem_range.mp hj)]
   rfl
 rw [H] at Q
 exact Q
theorem actual_dense_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<33)(hk:k<24):
 sumR ((List.range 57).map (fun j=>eval6 u i (map6 e (D6Direct566Source.sourceRow r j))* e.f (D6Direct566Data.weightAt j)*eval6 u i (map6 e (D6Direct566Data.colAt j k))))=0:=by
 exact D6Direct566SourceAll.actual_dense_kernel e u i hu hi r k hr hk
theorem source_kernel_cancel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(v:Nat→K)
 (hAv:∀r:Nat,r<33→sumR ((List.range 33).map (fun k=>eval6 u i (map6 e (D6Direct566Source.sourceRow r k))*v k))=0)
 (r:Nat)(hr:r<33):e.f D6Direct566IntegralPivotData.D * v r=0:=by
 let A:=fun r k=>eval6 u i (map6 e (D6Direct566Source.sourceRow r k))
 let C:=fun r j=>eval6 u i (map6 e (D6Direct566IntegralPivotData.C r j))
 apply dense_left_cancel (List.range 33) A C (e.f D6Direct566IntegralPivotData.D) v List.nodup_range _ _ r (List.mem_range.mpr hr)
 · intro r' hr' k hk
   have H:=dense_left e u i hu hi r' k (List.mem_range.mp hr') (List.mem_range.mp hk)
   have E:sumR ((List.range 33).map (fun j=>C r' j*A j k))=
       sumR ((List.range 33).map (fun j=>eval6 u i (map6 e (D6Direct566IntegralPivotData.C r' j))*e.f (D6Direct566IntegralPivotData.oneScale j)*eval6 u i (map6 e (D6Direct566IntegralPivotData.A j k)))):=by
     apply sumR_congr
     intro j hj
     unfold A C D6Direct566IntegralPivotData.oneScale
     rw [e.one,Lean.Grind.Semiring.mul_one,pivot_source j k (List.mem_range.mp hj) (List.mem_range.mp hk)]
   rw [E];exact H
 · intro r' hr'
   exact hAv r' (List.mem_range.mp hr')
#print axioms support_left
#print axioms support_right
#print axioms rowAt_source
#print axioms pivot_source
#print axioms dense_left
#print axioms dense_right
#print axioms actual_dense_kernel
#print axioms source_kernel_cancel
end D6Direct566OriginalDense
