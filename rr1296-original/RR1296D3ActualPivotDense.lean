import RR1296D3SparseDenseLookup
import RR1296D3Pivot522IntegralAll
import RR1296D3Pivot523IntegralAll
namespace RR1296D3ActualPivotDense
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3SparseDenseLookup
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  RR1296Portable.finForallDecidable n p d
def supportOK (row:Sparse):Prop :=
  (keys row).Nodup ∧ (keys row).all (fun j=>decide (j<18))=true
instance (row:Sparse):Decidable (supportOK row):=by unfold supportOK;infer_instance
theorem support_inside (row:Sparse)(h:supportOK row):
 ∀ j∈keys row,j∈List.range 18:=by
 intro j hj
 have H:=List.all_eq_true.mp h.2 j hj
 exact List.mem_range.mpr (of_decide_eq_true H)
theorem lookup_filter_lt (row:Sparse)(n j:Nat)(hj:j<n):
 D6Direct522Data.lookup j (row.filter (fun z=>decide (z.1<n)))=D6Direct522Data.lookup j row:=by
 induction row with
 | nil=>rfl
 | cons x xs ih=>
   rcases x with ⟨k,v⟩
   by_cases hk:k<n
   · simp [List.filter,hk,D6Direct522Data.lookup,ih]
   · have h:j≠k:=by omega
     simp [List.filter,hk,D6Direct522Data.lookup,h,ih]
theorem support522_left : ∀ r:Fin 18, supportOK (RR1296D3Pivot522IntegralData.CRow r.val) := by decide +kernel
theorem support522_right : ∀ r:Fin 18, supportOK ((RR1296D3Pivot522IntegralData.ARow r.val).filter (fun z=>decide (z.1<18))) := by decide +kernel
theorem support523_left : ∀ r:Fin 18, supportOK (RR1296D3Pivot523IntegralData.CRow r.val) := by decide +kernel
theorem support523_right : ∀ r:Fin 18, supportOK ((RR1296D3Pivot523IntegralData.ARow r.val).filter (fun z=>decide (z.1<18))) := by decide +kernel
variable {K:Type}[Lean.Grind.CommRing K]

theorem dense522_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<18)(hc:c<18):
 sumR ((List.range 18).map (fun j=>eval6 u i (map6 e (RR1296D3Pivot522IntegralData.C r j))*
    e.f (RR1296D3Pivot522IntegralData.oneScale j)*eval6 u i (map6 e (RR1296D3Pivot522IntegralData.A j c)))) =
 if r=c then e.f RR1296D3Pivot522IntegralData.D else 0 := by
 have Q:= RR1296D3Pivot522IntegralAll.eval_left e u i hu hi r c hr hc
 have hs:=support522_left ⟨r,hr⟩
 rw [scalarRow_lookup_dense _ (List.range 18) _ _ _ _ _ List.nodup_range hs.1 (support_inside _ hs)] at Q
 exact Q
theorem dense522_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<18)(hc:c<18):
 sumR ((List.range 18).map (fun j=>eval6 u i (map6 e (RR1296D3Pivot522IntegralData.A r j))*
    e.f (RR1296D3Pivot522IntegralData.oneScale j)*eval6 u i (map6 e (RR1296D3Pivot522IntegralData.C j c)))) =
 if r=c then e.f RR1296D3Pivot522IntegralData.D else 0 := by
 have Q:= RR1296D3Pivot522IntegralAll.eval_right e u i hu hi r c hr hc
 have hs:=support522_right ⟨r,hr⟩
 rw [scalarRow_lookup_dense _ (List.range 18) _ _ _ _ _ List.nodup_range hs.1 (support_inside _ hs)] at Q
 have H : ((List.range 18).map (fun j=>eval6 u i (map6 e (D6Direct522Data.lookup j
    ((RR1296D3Pivot522IntegralData.ARow r).filter (fun z=>decide (z.1<18)))))*e.f (RR1296D3Pivot522IntegralData.oneScale j)*
      eval6 u i (map6 e (RR1296D3Pivot522IntegralData.C j c)))) =
    ((List.range 18).map (fun j=>eval6 u i (map6 e (RR1296D3Pivot522IntegralData.A r j))*e.f (RR1296D3Pivot522IntegralData.oneScale j)*
      eval6 u i (map6 e (RR1296D3Pivot522IntegralData.C j c)))) := by
   apply List.map_congr_left
   intro j hj
   rw [lookup_filter_lt _ 18 j (List.mem_range.mp hj)]
   rfl
 rw [H] at Q
 exact Q

theorem dense523_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<18)(hc:c<18):
 sumR ((List.range 18).map (fun j=>eval6 u i (map6 e (RR1296D3Pivot523IntegralData.C r j))*
    e.f (RR1296D3Pivot523IntegralData.oneScale j)*eval6 u i (map6 e (RR1296D3Pivot523IntegralData.A j c)))) =
 if r=c then e.f RR1296D3Pivot523IntegralData.D else 0 := by
 have Q:= RR1296D3Pivot523IntegralAll.eval_left e u i hu hi r c hr hc
 have hs:=support523_left ⟨r,hr⟩
 rw [scalarRow_lookup_dense _ (List.range 18) _ _ _ _ _ List.nodup_range hs.1 (support_inside _ hs)] at Q
 exact Q
theorem dense523_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<18)(hc:c<18):
 sumR ((List.range 18).map (fun j=>eval6 u i (map6 e (RR1296D3Pivot523IntegralData.A r j))*
    e.f (RR1296D3Pivot523IntegralData.oneScale j)*eval6 u i (map6 e (RR1296D3Pivot523IntegralData.C j c)))) =
 if r=c then e.f RR1296D3Pivot523IntegralData.D else 0 := by
 have Q:= RR1296D3Pivot523IntegralAll.eval_right e u i hu hi r c hr hc
 have hs:=support523_right ⟨r,hr⟩
 rw [scalarRow_lookup_dense _ (List.range 18) _ _ _ _ _ List.nodup_range hs.1 (support_inside _ hs)] at Q
 have H : ((List.range 18).map (fun j=>eval6 u i (map6 e (D6Direct522Data.lookup j
    ((RR1296D3Pivot523IntegralData.ARow r).filter (fun z=>decide (z.1<18)))))*e.f (RR1296D3Pivot523IntegralData.oneScale j)*
      eval6 u i (map6 e (RR1296D3Pivot523IntegralData.C j c)))) =
    ((List.range 18).map (fun j=>eval6 u i (map6 e (RR1296D3Pivot523IntegralData.A r j))*e.f (RR1296D3Pivot523IntegralData.oneScale j)*
      eval6 u i (map6 e (RR1296D3Pivot523IntegralData.C j c)))) := by
   apply List.map_congr_left
   intro j hj
   rw [lookup_filter_lt _ 18 j (List.mem_range.mp hj)]
   rfl
 rw [H] at Q
 exact Q
#print axioms support_inside
#print axioms lookup_filter_lt
#print axioms support522_left
#print axioms support522_right
#print axioms support523_left
#print axioms support523_right
#print axioms dense522_left
#print axioms dense522_right
#print axioms dense523_left
#print axioms dense523_right
end RR1296D3ActualPivotDense
