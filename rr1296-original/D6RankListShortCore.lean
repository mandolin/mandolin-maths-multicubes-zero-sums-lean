import D6RankFourSmallCancel
namespace D6RankListShortCore
open D6RankTwoCore D6RankTwoKernelCore D6RankFourSmallCancel D6DirectListSum RR1296D3DenseCancellation
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
variable {K:Type}[Lean.Grind.CommRing K]
def updateList (A:Nat→Nat→K)(S:List Nat)(V:Nat→Nat→K)(r j:Nat):K:=
 A r j+sumR (S.map (fun p=>δ r p*V p j))
theorem sumR_zero (S:List Nat):sumR (S.map (fun _=>(0:K)))=0:=by
 induction S with
 | nil=>rfl
 | cons p S ih=>simp only [List.map_cons,sumR];rw [ih];grind
theorem dot_sum_right (js S:List Nat)(f:Nat→K)(G:Nat→Nat→K):
 dot js f (fun j=>sumR (S.map (fun p=>G p j)))=sumR (S.map (fun p=>dot js f (G p))) :=by
 induction S with
 | nil=>exact dot_zero js f
 | cons p S ih=>
   change dot js f (fun j=>G p j+sumR (S.map (fun p=>G p j)))=
    dot js f (G p)+sumR (S.map (fun p=>dot js f (G p)))
   rw [dot_add_right,ih]
theorem dot_sum_left (js S:List Nat)(f:Nat→K)(G:Nat→Nat→K):
 dot js (fun j=>sumR (S.map (fun p=>G p j))) f=sumR (S.map (fun p=>dot js (G p) f)):=by
 rw [dot_comm,dot_sum_right]
 apply sumR_congr
 intro p hp
 exact dot_comm js f (G p)
theorem updateList_dot (js S:List Nat)(A V:Nat→Nat→K)(Y:Nat→K)(r:Nat):
 dot js (updateList A S V r) Y=dot js (A r) Y+sumR (S.map (fun p=>δ r p*dot js (V p) Y)):=by
 unfold updateList
 rw [dot_add_left,dot_sum_left]
 congr 1
 apply sumR_congr
 intro p hp
 exact dot_scale_left js (δ r p) (V p) Y
theorem kernel_of_list_short (js S:List Nat)(A V:Nat→Nat→K)(X Y:Nat→K)(C:Nat→Nat→K)(r:Nat)(d a b:K)
 (hA:dot js (A r) X=0)
 (hC:∀p∈S,dot js (A r) (fun j=>C j p)=d*δ r p)
 (hcross:∀j∈js,(d*b)*Y j=(d*a)*X j-sumR (S.map (fun p=>(b*dot js (V p) Y)*C j p)))
 (hcancel:∀z:K,(d*b)*z=0→z=0):
 dot js (updateList A S V r) Y=0:=by
 have H:=dot_congr js (A r) (fun j=>(d*b)*Y j) (A r)
   (fun j=>(d*a)*X j-sumR (S.map (fun p=>(b*dot js (V p) Y)*C j p)))
   (fun j hj=>rfl) hcross
 rw [dot_scale_right,dot_sub_right,dot_scale_right,dot_sum_right,hA] at H
 have E:sumR (S.map (fun p=>dot js (A r) (fun j=>(b*dot js (V p) Y)*C j p)))=
    (d*b)*sumR (S.map (fun p=>δ r p*dot js (V p) Y)):=by
   rw [←sumR_mul_left]
   apply sumR_congr
   intro p hp
   rw [dot_scale_right,hC p hp]
   grind
 rw [E] at H
 rw [updateList_dot]
 apply hcancel
 grind
theorem left_list_relation (js S:List Nat)(hn:js.Nodup)(A C V:Nat→Nat→K)(Z:Nat→K)(d:K)
 (hs:∀p∈S,p∈js)
 (hCA:∀r∈js,∀c∈js,dot js (C r) (fun j=>A j c)=d*δ r c)
 (hNew:∀r∈js,dot js (updateList A S V r) Z=0)
 (r:Nat)(hr:r∈js):
 d*Z r=0-sumR (S.map (fun p=>dot js (V p) Z*C r p)):=by
 have E:∀j∈js,dot js (A j) Z=0-sumR (S.map (fun p=>dot js (V p) Z*δ j p)):=by
   intro j hj
   have H:=hNew j hj
   rw [updateList_dot] at H
   have Q:sumR (S.map (fun p=>δ j p*dot js (V p) Z))=sumR (S.map (fun p=>dot js (V p) Z*δ j p)):=by
     apply sumR_congr;intro p hp;grind
   rw [Q] at H
   grind
 have F:=dot_congr js (C r) (fun j=>dot js (A j) Z) (C r)
   (fun j=>0-sumR (S.map (fun p=>dot js (V p) Z*δ j p))) (fun j hj=>rfl) E
 rw [dot_sub_right,dot_sum_right,dot_zero,old_left_action js hn A C Z d hCA r hr] at F
 have Q:sumR (S.map (fun p=>dot js (C r) (fun j=>dot js (V p) Z*δ j p)))=
    sumR (S.map (fun p=>dot js (V p) Z*C r p)):=by
   apply sumR_congr
   intro p hp
   rw [dot_scale_right,dot_delta js hn (C r) p (hs p hp)]
 rw [Q] at F;exact F
theorem small_list_equation (js S:List Nat)(C V:Nat→Nat→K)(Z f:Nat→K)(d:K)
 (h:∀r∈js,d*Z r=0-sumR (S.map (fun p=>dot js (V p) Z*C r p))):
 d*dot js f Z+sumR (S.map (fun p=>VC js f C p*dot js (V p) Z))=0:=by
 have E:=dot_congr js f (fun r=>d*Z r) f
   (fun r=>0-sumR (S.map (fun p=>dot js (V p) Z*C r p))) (fun j hj=>rfl) h
 rw [dot_scale_right,dot_sub_right,dot_sum_right,dot_zero] at E
 have Q:sumR (S.map (fun p=>dot js f (fun j=>dot js (V p) Z*C j p)))=
   sumR (S.map (fun p=>VC js f C p*dot js (V p) Z)):=by
   apply sumR_congr
   intro p hp
   rw [dot_scale_right]
   unfold VC;grind
 rw [Q] at E
 grind
def smallB (js:List Nat)(C V:Nat→Nat→K)(d:K)(p q:Nat):K:=d*δ p q+VC js (V p) C q
theorem smallB_dot (js S:List Nat)(hn:S.Nodup)(C V:Nat→Nat→K)(d:K)(Z:Nat→K)(r:Nat)(hr:r∈S):
 dot S (smallB js C V d r) (fun p=>dot js (V p) Z)=
 d*dot js (V r) Z+sumR (S.map (fun p=>VC js (V r) C p*dot js (V p) Z)):=by
 unfold smallB
 rw [dot_add_left,dot_scale_left,dot_comm S (fun q=>δ r q)]
 have Q:(fun j:Nat=>(δ r j:K))=(fun j=>δ j r):=by funext j;exact delta_sym r j
 rw [Q,dot_delta S hn _ r hr]
 rfl
theorem new_cancel_of_small_left (js S:List Nat)(hn:js.Nodup)(hSn:S.Nodup)(A C V CB:Nat→Nat→K)(d D:K)(Z:Nat→K)
 (hs:∀p∈S,p∈js)
 (hCA:∀r∈js,∀c∈js,dot js (C r) (fun j=>A j c)=d*δ r c)
 (hB:∀r∈S,∀c∈S,dot S (CB r) (fun j=>smallB js C V d j c)=D*δ r c)
 (hNew:∀r∈js,dot js (updateList A S V r) Z=0)
 (hd:∀z:K,d*z=0→z=0)(hD:∀z:K,D*z=0→z=0)(r:Nat)(hr:r∈js):Z r=0:=by
 let J:=fun p=>dot js (V p) Z
 have R:=left_list_relation js S hn A C V Z d hs hCA hNew
 have BJ:∀r∈S,dot S (smallB js C V d r) J=0:=by
   intro p hp
   unfold J
   rw [smallB_dot js S hSn C V d Z p hp]
   exact small_list_equation js S C V Z (V p) d R
 have Jzero (p:Nat)(hp:p∈S):J p=0:=by
   have H:=dense_left_cancel S (smallB js C V d) CB D J hSn
      (by intro a ha c hc;have Q:=hB a ha c hc;unfold dot δ at Q;by_cases h:a=c <;> simp [h] at Q ⊢ <;> grind)
      (fun a ha=>BJ a ha) p hp
   exact hD _ H
 have H:=R r hr
 have Q:sumR (S.map (fun p=>dot js (V p) Z*C r p))=0:=by
   have E:sumR (S.map (fun p=>dot js (V p) Z*C r p))=sumR (S.map (fun _=>0)):=by
     apply sumR_congr
     intro p hp
     have Jp:=Jzero p hp
     change dot js (V p) Z=0 at Jp
     rw [Jp];grind
   rw [E]
   exact sumR_zero S
 rw [Q] at H
 exact hd _ (by grind)
#print axioms dot_sum_right
#print axioms updateList_dot
#print axioms kernel_of_list_short
#print axioms left_list_relation
#print axioms small_list_equation
#print axioms smallB_dot
#print axioms new_cancel_of_small_left
end D6RankListShortCore