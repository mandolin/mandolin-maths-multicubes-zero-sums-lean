import D6Direct558Physical
import D6DirectNormalizedReferenceField
namespace D6Direct558LeadingFailure
open D6Direct558Physical D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
theorem physical27_zero (e:Emb Int K)(u i:K):physical e u i 0 27=0:=by
 have H:D6Direct558Data.colAt 27 0=zero6:=by decide +kernel
 unfold physical
 rw [H,map6_zero,eval6_zero]
 grind
theorem physical26_nonzero (e:Emb Int K)(u i:K):physical e u i 0 26≠0:=by
 have H:=physical_free_eval e u i 0 0 (by decide) (by decide)
 change physical e u i 0 26=e.f (D6Direct558Data.lc[0]?.getD 0) at H
 rw [H]
 intro h
 have hn:(D6Direct558Data.lc[0]?.getD 0)≠0:=by decide +kernel
 apply hn
 apply e.inject _ 0
 rw [h,e.zero]
theorem tail_zero (e:Emb Int K)(u i:K)(j:Nat)(hj:27≤j)(ht:j<51):physical e u i 0 j=0:=by
 by_cases h:j=27
 · rw [h];exact physical27_zero e u i
 · let k:=j-27
   have hk:k<24:=by dsimp [k];omega
   have hn:k≠0:=by dsimp [k];omega
   have E:D6Direct558Free.freeIndex k=j:=by unfold D6Direct558Free.freeIndex;rw [if_neg hn];dsimp [k];omega
   have H:=physical_free_eval e u i k 0 hk (by decide)
   rw [E,if_neg hn] at H
   exact H
theorem actual_leading_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r:Nat)(hr:r<27):
 sumR ((List.range 27).map (fun j=>eval6 u i (map6 e (D6Direct558Source.sourceRow r j))*physical e u i 0 j))=0:=by
 let A:=fun j=>eval6 u i (map6 e (D6Direct558Source.sourceRow r j))
 let x:=physical e u i 0
 have hx:sumR ((List.range 51).map (fun j=>A j*x j))=0:=actual_physical_kernel e u i hu hi r 0 hr (by decide)
 have hy:sumR ((List.range 51).map (fun j=>A j*(0:K)))=0:=by
   have E:((List.range 51).map (fun j=>A j*(0:K)))=((List.range 51).map (fun _=>(0:K))) := by apply List.map_congr_left;intro j hj;grind
   rw [E]
   have hz:∀ l:List Nat,sumR (l.map (fun _=>(0:K)))=0:=by
     intro l
     induction l with
     | nil=>rfl
     | cons a l ih=>simp only [List.map_cons,sumR,ih];grind
   exact hz _
 have H:=prefix_difference_zero 27 24 A x (fun _=>(0:K)) hx hy (fun j hj ht=>tail_zero e u i j hj ht)
 have E:sumR ((List.range 27).map (fun j=>A j*(x j-(0:K))))=sumR ((List.range 27).map (fun j=>A j*x j)):=by
   apply sumR_congr;intro j hj;grind
 rw [E] at H
 exact H
#print axioms physical27_zero
#print axioms physical26_nonzero
#print axioms tail_zero
#print axioms actual_leading_kernel
end D6Direct558LeadingFailure
