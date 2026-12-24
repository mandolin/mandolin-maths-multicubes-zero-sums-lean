import D6RankFour541Normalized
import D6RankTwoKernelCore
import D6Direct523Free
namespace D6RankFour541Kernel
open D6RankTwoCore D6RankTwoKernelCore D6RankFourCore D6RankFour541 D6Direct541Source D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore RR1296D3SparseDenseLookup D6DirectOriginalDenseCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
def physical0 (e:Emb Int K)(u i:K)(k j:Nat):K:=
 e.f (D6Direct523.weightAt j)*eval6 u i (map6 e (D6Direct523.colAt j k))
def pad (C:Nat→Nat→K)(c j:Nat):K:=if j<18 then C j c else 0
def midA (e:Emb Int K)(u i:K):Nat→Nat→K:=update (oldA e u i) 15 17 (v e u i) (w e u i)
def X1 (e:Emb Int K)(u i:K)(k:Nat):Nat→K:=
 kernelUpdate (List.range 42) (physical0 e u i k) (pad (oldC e u i) 15) (pad (oldC e u i) 17) (v e u i) (w e u i) (d0 e)
def X2 (e:Emb Int K)(u i:K)(k:Nat):Nat→K:=
 kernelUpdate (List.range 42) (X1 e u i k) (pad (C1 e u i) 14) (pad (C1 e u i) 16) (x e u i) (y e u i) (d1 e u i)
theorem dot_pad (f:Nat→K)(C:Nat→Nat→K)(c:Nat):
 dot (List.range 42) f (pad C c)=dot (List.range 18) f (fun j=>C j c):=by
 unfold dot
 have H:=sumR_range_trim 18 24 (fun j=>f j*pad C c j) (by
   intro j hj ht
   unfold pad
   simp [show ¬j<18 by omega]
   grind)
 change sumR ((List.range 42).map (fun j=>f j*pad C c j))=_ at H
 rw [H]
 apply sumR_congr
 intro j hj
 unfold pad
 rw [if_pos (List.mem_range.mp hj)]
theorem oldA_source (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<18)(hc:c<42):
 oldA e u i r c=eval6 u i (map6 e (D6Direct523Source.sourceRow (perm r) c)):=by
 unfold oldA D6RankFour541.ev
 rw [RR1296D3Pivot523IntegralData.A_eq _ _ (perm_lt r hr),←D6Direct523SourceAll.source_sparse_all _ (perm_lt r hr)]
 unfold D6Direct523SourceAll.sparseRow D6Direct523SourceAll.denseRow
 rw [lookup_filtered_map _ _ _ List.nodup_range,if_pos (List.mem_range.mpr hc)]
theorem old_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<18)(hk:k<24):
 dot (List.range 42) (oldA e u i r) (physical0 e u i k)=0:=by
 have H:=D6Direct523SourceAll.source_dense_root e u i hu hi (perm r) k (perm_lt r hr) hk
 rw [scalarRow_entry_sum] at H
 unfold D6Direct523SourceAll.denseRow at H
 rw [List.map_map] at H
 unfold dot physical0
 have E:sumR ((List.range 42).map (fun j=>oldA e u i r j*(e.f (D6Direct523.weightAt j)*eval6 u i (map6 e (D6Direct523.colAt j k)))))=
   sumR ((List.range 42).map ((fun z=>eval6 u i (map6 e z.2)*e.f (D6Direct523.weightAt z.1)*eval6 u i (map6 e (D6Direct523.colAt z.1 k))) ∘ fun j=>(j,D6Direct523Source.sourceRow (perm r) j))) :=by
   apply sumR_congr
   intro j hj
   rw [oldA_source e u i r j hr (List.mem_range.mp hj)]
   dsimp [Function.comp_def]
   grind
 rw [E];exact H
theorem first_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<18)(hc:c<18):
 dot (List.range 18) (midA e u i r) (fun j=>C1 e u i j c)=d1 e u i*δ r c:=by
 exact inverse_right (List.range 18) (oldA e u i) (oldC e u i) (d0 e) (fun a ha b hb=>old_right e u i hu hi a b ha hb) 15 17 (by decide) (by decide) (by decide) (v e u i) (w e u i) r c (List.mem_range.mpr hr) (List.mem_range.mpr hc)
theorem first_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<18)(hk:k<24):
 dot (List.range 42) (midA e u i r) (X1 e u i k)=0:=by
 have hp:=old_right e u i hu hi r 15 (List.mem_range.mpr hr) (by decide)
 have hq:=old_right e u i hu hi r 17 (List.mem_range.mpr hr) (by decide)
 have hf:dot (List.range 42) (oldA e u i r) (pad (oldC e u i) 15)=d0 e*δ r 15:=by rw [dot_pad];exact hp
 have hg:dot (List.range 42) (oldA e u i r) (pad (oldC e u i) 17)=d0 e*δ r 17:=by rw [dot_pad];exact hq
 exact kernel_update (List.range 42) (oldA e u i) (physical0 e u i k) (pad (oldC e u i) 15) (pad (oldC e u i) 17) (v e u i) (w e u i) (d0 e) 15 17 r (old_kernel e u i hu hi r k hr hk) hf hg
theorem second_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<18)(hk:k<24):
 dot (List.range 42) (newA e u i r) (X2 e u i k)=0:=by
 have hp:=first_right e u i hu hi r 14 hr (by decide)
 have hq:=first_right e u i hu hi r 16 hr (by decide)
 have hf:dot (List.range 42) (midA e u i r) (pad (C1 e u i) 14)=d1 e u i*δ r 14:=by rw [dot_pad];exact hp
 have hg:dot (List.range 42) (midA e u i r) (pad (C1 e u i) 16)=d1 e u i*δ r 16:=by rw [dot_pad];exact hq
 have H:=kernel_update (List.range 42) (midA e u i) (X1 e u i k) (pad (C1 e u i) 14) (pad (C1 e u i) 16) (x e u i) (y e u i) (d1 e u i) 14 16 r (first_kernel e u i hu hi r k hr hk) hf hg
 unfold X2
 rw [←H]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact actual_update e u i r j hr
 · intro j hj;rfl
theorem free1 (e:Emb Int K)(u i:K)(k j:Nat)(hj:18≤j):
 X1 e u i k j=det1 e u i*physical0 e u i k j:=by
 have h1:pad (oldC e u i) 15 j=0:=by unfold pad;rw [if_neg (by omega)]
 have h2:pad (oldC e u i) 17 j=0:=by unfold pad;rw [if_neg (by omega)]
 unfold X1
 rw [kernel_free _ _ _ _ _ _ _ _ h1 h2,dot_pad,dot_pad,dot_pad,dot_pad]
 rfl
theorem free2 (e:Emb Int K)(u i:K)(k j:Nat)(hj:18≤j):
 X2 e u i k j=detNext e u i*(det1 e u i*physical0 e u i k j):=by
 have h1:pad (C1 e u i) 14 j=0:=by unfold pad;rw [if_neg (by omega)]
 have h2:pad (C1 e u i) 16 j=0:=by unfold pad;rw [if_neg (by omega)]
 unfold X2
 rw [kernel_free _ _ _ _ _ _ _ _ h1 h2,dot_pad,dot_pad,dot_pad,dot_pad]
 change detNext e u i*X1 e u i k j=_
 rw [free1 e u i k j hj]
theorem source_second_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<18)(hk:k<24):
 sumR ((List.range 42).map (fun j=>eval6 u i (map6 e (D6Direct541Source.sourceRow r j))*X2 e u i k j))=0:=by
 have H:=second_kernel e u i hu hi r k hr hk
 have E:dot (List.range 42) (newA e u i r) (X2 e u i k)=
    sumR ((List.range 42).map (fun j=>eval6 u i (map6 e (D6Direct541Source.sourceRow r j))*X2 e u i k j)):=by
   unfold dot
   apply sumR_congr
   intro j hj
   rw [D6RankFour541Base.newA_source e u i r j hr (List.mem_range.mp hj)]
 rw [E] at H
 exact H
theorem physical0_free (e:Emb Int K)(u i:K)(k s:Nat)(hk:k<24)(hs:s<24):
 physical0 e u i k (18+s)=if s=k then e.f (D6Direct523.lc[k]?.getD 0) else 0:=by
 have H:=congrArg (fun z=>eval6 u i (map6 e z)) (D6Direct523Free.free_block s k hs hk)
 rw [map6_scale,eval6_scale] at H
 change physical0 e u i k (18+s)=_ at H
 by_cases hh:s=k
 · rw [if_pos hh] at H ⊢
   have S:eval6 u i (map6 e (D6Direct523Free.scalar6 (D6Direct523.lc[k]?.getD 0)))=e.f (D6Direct523.lc[k]?.getD 0):=by
     simp [D6Direct523Free.scalar6,map6,map3,eval6,eval3,zero3,e.zero];grind
   rw [S] at H;exact H
 · rw [if_neg hh,map6_zero,eval6_zero] at H
   simpa only [if_neg hh] using H
theorem updated_free541 (e:Emb Int K)(u i:K)(k s:Nat)(hk:k<24)(hs:s<24):
 X2 e u i k (18+s)=(det1 e u i*detNext e u i)*(if s=k then e.f (D6Direct523.lc[k]?.getD 0) else 0):=by
 rw [free2 e u i k (18+s) (by omega),physical0_free e u i k s hk hs]
 grind
theorem cross_scale541 {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(k j:Nat)(hk:k<24)(hj:j<42):
 e.f (D6Direct541Data.lc[k]?.getD 0)*X2 e u i k j=
 (det1 e u i*detNext e u i)*e.f (D6Direct523.lc[k]?.getD 0)*D6RankFour541Base.physical e u i k j:=by
 let a:=e.f (D6Direct541Data.lc[k]?.getD 0)
 let b:=(det1 e u i*detNext e u i)*e.f (D6Direct523.lc[k]?.getD 0)
 let x:=fun j=>a*X2 e u i k j
 let y:=fun j=>b*D6RankFour541Base.physical e u i k j
 have hx:∀r:Nat,r<18→sumR ((List.range 42).map (fun j=>eval6 u i (map6 e (D6Direct541Source.sourceRow r j))*x j))=0:=by
   intro r hr
   have E:sumR ((List.range 42).map (fun j=>eval6 u i (map6 e (D6Direct541Source.sourceRow r j))*x j))=
      a*sumR ((List.range 42).map (fun j=>eval6 u i (map6 e (D6Direct541Source.sourceRow r j))*X2 e u i k j)):=by
     rw [←sumR_mul_left]
     apply sumR_congr
     intro j hj
     unfold x
     grind
   rw [E,source_second_kernel e u i hu hi r k hr hk];grind
 have hy:∀r:Nat,r<18→sumR ((List.range 42).map (fun j=>eval6 u i (map6 e (D6Direct541Source.sourceRow r j))*y j))=0:=by
   intro r hr
   have E:sumR ((List.range 42).map (fun j=>eval6 u i (map6 e (D6Direct541Source.sourceRow r j))*y j))=
      b*sumR ((List.range 42).map (fun j=>eval6 u i (map6 e (D6Direct541Source.sourceRow r j))*D6RankFour541Base.physical e u i k j)):=by
     rw [←sumR_mul_left]
     apply sumR_congr
     intro j hj
     unfold y
     grind
   rw [E,D6RankFour541Normalized.actual_physical_kernel e u i hu hi r k hr hk];grind
 have hf:∀j:Nat,18≤j→j<42→x j=y j:=by
   intro j h1 h2
   let s:=j-18
   have H:s<24:=by dsimp [s];omega
   have E:j=18+s:=by dsimp [s];omega
   rw [E]
   unfold x y
   rw [updated_free541 e u i k s hk H,D6RankFour541Base.physical_free_eval e u i s k H hk]
   unfold a b
   by_cases h:s=k <;> simp [h] <;> grind
 change x j=y j
 by_cases h:j<18
 · have Hp:∀r:Nat,r<18→sumR ((List.range 18).map (fun k=>eval6 u i (map6 e (D6Direct541Source.sourceRow r k))*(x k-y k)))=0:=by
     intro r hr
     exact prefix_difference_zero 18 24 (fun j=>eval6 u i (map6 e (D6Direct541Source.sourceRow r j))) x y (hx r hr) (hy r hr) hf
   have Hd:=D6RankFour541Base.source_kernel_cancel e u i hu hi (fun j=>x j-y j) Hp j h
   have Hz:=D6RankFour541Base.field_scale_cancel e u i hu hi _ Hd
   grind
 · exact hf j (by omega) hj
#print axioms dot_pad
#print axioms old_kernel
#print axioms first_kernel
#print axioms second_kernel
#print axioms free1
#print axioms free2
#print axioms source_second_kernel
#print axioms physical0_free
#print axioms updated_free541
#print axioms cross_scale541
end D6RankFour541Kernel
