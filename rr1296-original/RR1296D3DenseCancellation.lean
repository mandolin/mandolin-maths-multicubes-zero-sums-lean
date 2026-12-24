import RR1296D3ActualPivotDense
namespace RR1296D3DenseCancellation
open D6DirectListSum RR1296D3SparseDenseLookup RR1296D3ActualPivotDense
open D6DirectWeightedBasisCore D6InjectiveRing
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
variable {K:Type}[Lean.Grind.CommRing K]
theorem sumR_congr (js:List Nat)(f g:Nat→K)(h:∀ j∈js,f j=g j):
 sumR (js.map f)=sumR (js.map g):=by
 congr 1
 exact List.map_congr_left h
theorem sumR_mul_left (js:List Nat)(c:K)(f:Nat→K):
 sumR (js.map (fun j=>c*f j))=c*sumR (js.map f):=by
 induction js with
 | nil=>simp only [List.map_nil,sumR];grind
 | cons a as ih=>simp only [List.map_cons,sumR,ih];grind
theorem sumR_mul_right (js:List Nat)(c:K)(f:Nat→K):
 sumR (js.map (fun j=>f j*c))=sumR (js.map f)*c:=by
 induction js with
 | nil=>simp only [List.map_nil,sumR];grind
 | cons a as ih=>simp only [List.map_cons,sumR,ih];grind
theorem sumR_map_zero (js:List Nat):sumR (js.map (fun _=>(0:K)))=0:=by
 induction js with
 | nil=>rfl
 | cons a as ih=>simp only [List.map_cons,sumR,ih];grind
theorem sumR_swap (js ks:List Nat)(f:Nat→Nat→K):
 sumR (js.map (fun j=>sumR (ks.map (fun k=>f j k))))=
 sumR (ks.map (fun k=>sumR (js.map (fun j=>f j k)))) := by
 induction js with
 | nil=>
   simp only [List.map_nil,sumR]
   exact (sumR_map_zero ks).symm
 | cons j js ih=>
   simp only [List.map_cons,sumR]
   rw [sumR_map_add,←ih]
/-- Left inverse times D gives exact cancellation without division. All
    sums use the SAME ordered finite list, no transpose or missing terms. -/
theorem dense_left_cancel (js:List Nat)(A C:Nat→Nat→K)(d:K)(v:Nat→K)
 (hn:js.Nodup)(hCA:∀ r∈js,∀ k∈js,
   sumR (js.map (fun j=>C r j*A j k))=if r=k then d else 0)
 (hAv:∀ r∈js,sumR (js.map (fun k=>A r k*v k))=0)
 (r:Nat)(hr:r∈js):d*v r=0:=by
 have h0:sumR (js.map (fun j=>C r j*sumR (js.map (fun k=>A j k*v k))))=0 := by
   rw [sumR_congr js _ (fun _=>0) (by intro j hj;rw [hAv j hj];grind)]
   exact sumR_map_zero js
 have h1:sumR (js.map (fun j=>sumR (js.map (fun k=>C r j*A j k*v k))))=0:=by
   have E:sumR (js.map (fun j=>sumR (js.map (fun k=>C r j*A j k*v k)))) =
       sumR (js.map (fun j=>C r j*sumR (js.map (fun k=>A j k*v k)))):=by
     apply sumR_congr
     intro j hj
     rw [←sumR_mul_left]
     apply sumR_congr
     intro k hk
     grind
   rw [E,h0]
 rw [sumR_swap] at h1
 have E:sumR (js.map (fun k=>sumR (js.map (fun j=>C r j*A j k*v k))))=
   sumR (js.map (fun k=>if k=r then d*v r else 0)):=by
   apply sumR_congr
   intro k hk
   rw [sumR_mul_right,hCA r hr k hk]
   by_cases H:k=r
   · subst k;simp
   · simp [H,Ne.symm H];grind
 rw [E,sumR_spike js r (d*v r) hn,if_pos hr] at h1
 exact h1

theorem dense522_kernel_cancel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(v:Nat→K)
 (hAv:∀ r:Nat,r<18→sumR ((List.range 18).map (fun k=>eval6 u i (map6 e (RR1296D3Pivot522IntegralData.A r k))*v k))=0)
 (r:Nat)(hr:r<18):e.f RR1296D3Pivot522IntegralData.D * v r=0 := by
 let A:=fun r k=>eval6 u i (map6 e (RR1296D3Pivot522IntegralData.A r k))
 let C:=fun r j=>eval6 u i (map6 e (RR1296D3Pivot522IntegralData.C r j))
 apply dense_left_cancel (List.range 18) A C (e.f RR1296D3Pivot522IntegralData.D) v List.nodup_range _ _ r (List.mem_range.mpr hr)
 · intro r' hr' k hk
   have H:=dense522_left e u i hu hi r' k (List.mem_range.mp hr') (List.mem_range.mp hk)
   simpa only [A,C,RR1296D3Pivot522IntegralData.oneScale,e.one,Lean.Grind.Semiring.mul_one] using H
 · intro r' hr'
   exact hAv r' (List.mem_range.mp hr')

theorem dense523_kernel_cancel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(v:Nat→K)
 (hAv:∀ r:Nat,r<18→sumR ((List.range 18).map (fun k=>eval6 u i (map6 e (RR1296D3Pivot523IntegralData.A r k))*v k))=0)
 (r:Nat)(hr:r<18):e.f RR1296D3Pivot523IntegralData.D * v r=0 := by
 let A:=fun r k=>eval6 u i (map6 e (RR1296D3Pivot523IntegralData.A r k))
 let C:=fun r j=>eval6 u i (map6 e (RR1296D3Pivot523IntegralData.C r j))
 apply dense_left_cancel (List.range 18) A C (e.f RR1296D3Pivot523IntegralData.D) v List.nodup_range _ _ r (List.mem_range.mpr hr)
 · intro r' hr' k hk
   have H:=dense523_left e u i hu hi r' k (List.mem_range.mp hr') (List.mem_range.mp hk)
   simpa only [A,C,RR1296D3Pivot523IntegralData.oneScale,e.one,Lean.Grind.Semiring.mul_one] using H
 · intro r' hr'
   exact hAv r' (List.mem_range.mp hr')
#print axioms sumR_congr
#print axioms sumR_mul_left
#print axioms sumR_mul_right
#print axioms sumR_map_zero
#print axioms sumR_swap
#print axioms dense_left_cancel
#print axioms dense522_kernel_cancel
#print axioms dense523_kernel_cancel
end RR1296D3DenseCancellation
