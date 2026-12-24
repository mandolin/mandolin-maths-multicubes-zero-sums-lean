import D6DirectOriginalNormalizationCore
namespace D6RankTwoCore
open D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore RR1296D3SparseDenseLookup
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
variable {K:Type}[Lean.Grind.CommRing K]
def dot (js:List Nat)(f g:Nat→K):K:=sumR (js.map (fun j=>f j*g j))
def δ (r c:Nat):K:=if r=c then 1 else 0
theorem dot_congr (js:List Nat)(f g f' g':Nat→K)(hf:∀j∈js,f j=f' j)(hg:∀j∈js,g j=g' j):
 dot js f g=dot js f' g':=by
 unfold dot
 apply sumR_congr
 intro j hj;rw [hf j hj,hg j hj]
theorem dot_comm (js:List Nat)(f g:Nat→K):dot js f g=dot js g f:=by
 unfold dot
 apply sumR_congr
 intro j hj;grind
theorem dot_add_left (js:List Nat)(f g h:Nat→K):dot js (fun j=>f j+g j) h=dot js f h+dot js g h:=by
 unfold dot
 rw [←sumR_map_add]
 apply sumR_congr
 intro j hj;grind
theorem dot_sub_left (js:List Nat)(f g h:Nat→K):dot js (fun j=>f j-g j) h=dot js f h-dot js g h:=by
 unfold dot
 rw [←sumR_map_sub]
 apply sumR_congr
 intro j hj;grind
theorem dot_scale_left (js:List Nat)(c:K)(f g:Nat→K):dot js (fun j=>c*f j) g=c*dot js f g:=by
 unfold dot
 rw [←sumR_mul_left]
 apply sumR_congr
 intro j hj;grind
theorem dot_add_right (js:List Nat)(f g h:Nat→K):dot js f (fun j=>g j+h j)=dot js f g+dot js f h:=by
 rw [dot_comm,dot_add_left,dot_comm js g f,dot_comm js h f]
theorem dot_sub_right (js:List Nat)(f g h:Nat→K):dot js f (fun j=>g j-h j)=dot js f g-dot js f h:=by
 rw [dot_comm,dot_sub_left,dot_comm js g f,dot_comm js h f]
theorem dot_scale_right (js:List Nat)(c:K)(f g:Nat→K):dot js f (fun j=>c*g j)=c*dot js f g:=by
 rw [dot_comm,dot_scale_left,dot_comm js g f]
theorem dot_delta (js:List Nat)(hn:js.Nodup)(f:Nat→K)(p:Nat)(hp:p∈js):
 dot js f (fun j=>δ j p)=f p:=by
 unfold dot
 have E:sumR (js.map (fun j=>f j*δ j p))=sumR (js.map (fun j=>if j=p then f p else 0)):=by
   apply sumR_congr
   intro j hj
   by_cases h:j=p
   · subst j;simp [δ];grind
   · simp [δ,h];grind
 rw [E,sumR_spike js p (f p) hn,if_pos hp]
theorem dot_assoc (js:List Nat)(f:Nat→K)(A:Nat→Nat→K)(g:Nat→K):
 dot js (fun j=>dot js f (fun k=>A k j)) g = dot js f (fun k=>dot js (A k) g):=by
 unfold dot
 have E:sumR (js.map (fun j=>sumR (js.map (fun k=>f k*A k j))*g j))=
     sumR (js.map (fun j=>sumR (js.map (fun k=>f k*A k j*g j)))):=by
   apply sumR_congr
   intro j hj
   rw [sumR_mul_right]
 rw [E,sumR_swap]
 apply sumR_congr
 intro k hk
 rw [←sumR_mul_left]
 apply sumR_congr
 intro j hj
 grind
def update (A:Nat→Nat→K)(p q:Nat)(v w:Nat→K)(r c:Nat):K:=
 A r c+δ r p*v c+δ r q*w c
def VC (js:List Nat)(v:Nat→K)(C:Nat→Nat→K)(c:Nat):K:=dot js v (fun j=>C j c)
def b11 (js:List Nat)(d:K)(C:Nat→Nat→K)(p:Nat)(v:Nat→K):K:=d+VC js v C p
def b12 (js:List Nat)(C:Nat→Nat→K)(q:Nat)(v:Nat→K):K:=VC js v C q
def b21 (js:List Nat)(C:Nat→Nat→K)(p:Nat)(w:Nat→K):K:=VC js w C p
def b22 (js:List Nat)(d:K)(C:Nat→Nat→K)(q:Nat)(w:Nat→K):K:=d+VC js w C q
def det2 (a b c d:K):K:=a*d-b*c
def updateInverse (js:List Nat)(C:Nat→Nat→K)(p q:Nat)(v w:Nat→K)(d:K)(r c:Nat):K:=
 let a:=b11 js d C p v
 let b:=b12 js C q v
 let e:=b21 js C p w
 let f:=b22 js d C q w
 det2 a b e f*C r c-(C r p*f-C r q*e)*VC js v C c-(C r q*a-C r p*b)*VC js w C c
theorem row_update_mul (js:List Nat)(A C:Nat→Nat→K)(p q:Nat)(v w:Nat→K)(r c:Nat):
 dot js (update A p q v w r) (fun j=>C j c)=dot js (A r) (fun j=>C j c)+δ r p*VC js v C c+δ r q*VC js w C c:=by
 unfold update VC
 rw [dot_add_left,dot_add_left,dot_scale_left,dot_scale_left]
theorem mul_row_update (js:List Nat)(hn:js.Nodup)(A:Nat→Nat→K)(u v w:Nat→K)(p q c:Nat)(hp:p∈js)(hq:q∈js):
 dot js u (fun j=>update A p q v w j c)=dot js u (fun j=>A j c)+u p*v c+u q*w c:=by
 unfold update
 rw [dot_add_right,dot_add_right]
 have h (s:Nat)(x:K)(hs:s∈js):dot js u (fun j=>δ j s*x)=u s*x:=by
   have E:dot js u (fun j=>δ j s*x)=dot js u (fun j=>x*δ j s):=by
     apply dot_congr js u _ u _
     · intro j hj;rfl
     · intro j hj;grind
   rw [E,dot_scale_right,dot_delta js hn u s hs];grind
 rw [h p (v c) hp,h q (w c) hq]
theorem vc_mul_old (js:List Nat)(hn:js.Nodup)(A C:Nat→Nat→K)(d:K)
 (hCA:∀r∈js,∀c∈js,dot js (C r) (fun j=>A j c)=d*δ r c)(v:Nat→K)(c:Nat)(hc:c∈js):
 dot js (VC js v C) (fun j=>A j c)=d*v c:=by
 unfold VC
 rw [dot_assoc]
 have E:dot js v (fun k=>dot js (C k) (fun j=>A j c))=dot js v (fun k=>d*δ k c):=by
   apply dot_congr js v _ v _
   · intro j hj;rfl
   · intro j hj;exact hCA j hj c hc
 rw [E,dot_scale_right,dot_delta js hn v c hc]
theorem inverse_left (js:List Nat)(hn:js.Nodup)(A C:Nat→Nat→K)(d:K)
 (hCA:∀r∈js,∀c∈js,dot js (C r) (fun j=>A j c)=d*δ r c)
 (p q:Nat)(hp:p∈js)(hq:q∈js)(v w:Nat→K)(r c:Nat)(hr:r∈js)(hc:c∈js):
 dot js (updateInverse js C p q v w d r) (fun j=>update A p q v w j c)
 = (d*det2 (b11 js d C p v) (b12 js C q v) (b21 js C p w) (b22 js d C q w))*δ r c:=by
 unfold updateInverse
 dsimp only
 rw [dot_sub_left,dot_sub_left,dot_scale_left,dot_scale_left,dot_scale_left]
 rw [mul_row_update js hn A (C r) v w p q c hp hq,hCA r hr c hc]
 rw [mul_row_update js hn A (VC js v C) v w p q c hp hq,vc_mul_old js hn A C d hCA v c hc]
 rw [mul_row_update js hn A (VC js w C) v w p q c hp hq,vc_mul_old js hn A C d hCA w c hc]
 unfold b11 b12 b21 b22 det2
 grind
theorem inverse_right (js:List Nat)(A C:Nat→Nat→K)(d:K)
 (hAC:∀r∈js,∀c∈js,dot js (A r) (fun j=>C j c)=d*δ r c)
 (p q:Nat)(hp:p∈js)(hq:q∈js)(hpq:p≠q)(v w:Nat→K)(r c:Nat)(hr:r∈js)(hc:c∈js):
 dot js (update A p q v w r) (fun j=>updateInverse js C p q v w d j c)
 = (d*det2 (b11 js d C p v) (b12 js C q v) (b21 js C p w) (b22 js d C q w))*δ r c:=by
 unfold updateInverse
 dsimp only
 rw [dot_sub_right,dot_sub_right,dot_scale_right]
 have E (x y:K):dot js (update A p q v w r) (fun j=>(C j p*x-C j q*y)*VC js v C c)=
   (dot js (update A p q v w r) (fun j=>C j p)*x-dot js (update A p q v w r) (fun j=>C j q)*y)*VC js v C c:=by
   have H:dot js (update A p q v w r) (fun j=>(C j p*x-C j q*y)*VC js v C c)=
      VC js v C c*dot js (update A p q v w r) (fun j=>x*C j p-y*C j q):=by
     rw [←dot_scale_right]
     apply dot_congr js _ _ _ _
     · intro j hj;rfl
     · intro j hj;grind
   rw [H,dot_sub_right,dot_scale_right,dot_scale_right];grind
 have F (x y:K):dot js (update A p q v w r) (fun j=>(C j q*x-C j p*y)*VC js w C c)=
   (dot js (update A p q v w r) (fun j=>C j q)*x-dot js (update A p q v w r) (fun j=>C j p)*y)*VC js w C c:=by
   have H:dot js (update A p q v w r) (fun j=>(C j q*x-C j p*y)*VC js w C c)=
      VC js w C c*dot js (update A p q v w r) (fun j=>x*C j q-y*C j p):=by
     rw [←dot_scale_right]
     apply dot_congr js _ _ _ _
     · intro j hj;rfl
     · intro j hj;grind
   rw [H,dot_sub_right,dot_scale_right,dot_scale_right];grind
 rw [E,F]
 rw [row_update_mul,hAC r hr c hc,row_update_mul,hAC r hr p hp,row_update_mul,hAC r hr q hq]
 unfold b11 b12 b21 b22 det2
 grind
#print axioms dot_congr
#print axioms dot_delta
#print axioms dot_assoc
#print axioms row_update_mul
#print axioms mul_row_update
#print axioms inverse_left
#print axioms inverse_right
end D6RankTwoCore
