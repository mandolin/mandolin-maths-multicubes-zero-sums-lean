import D6RankTwoCore
namespace D6RankTwoKernelCore
open D6RankTwoCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
def kernelUpdate (js:List Nat)(x f g v w:Nat→K)(d:K)(j:Nat):K:=
 let a:=d+dot js v f
 let b:=dot js v g
 let c:=dot js w f
 let e:=d+dot js w g
 det2 a b c e*x j-(f j*e-g j*c)*dot js v x-(g j*a-f j*b)*dot js w x
theorem dot_lin_sub (js:List Nat)(A f g:Nat→K)(a b c:K):
 dot js A (fun j=>(f j*a-g j*b)*c)=(dot js A f*a-dot js A g*b)*c:=by
 have E:dot js A (fun j=>(f j*a-g j*b)*c)=dot js A (fun j=>c*(a*f j-b*g j)):=by
   apply dot_congr js _ _ _ _
   · intro j hj;rfl
   · intro j hj;grind
 rw [E,dot_scale_right,dot_sub_right,dot_scale_right,dot_scale_right];grind
theorem row_update_dot (js:List Nat)(A:Nat→Nat→K)(p q:Nat)(v w x:Nat→K)(r:Nat):
 dot js (update A p q v w r) x=dot js (A r) x+δ r p*dot js v x+δ r q*dot js w x:=by
 unfold update
 rw [dot_add_left,dot_add_left,dot_scale_left,dot_scale_left]
theorem kernel_update (js:List Nat)(A:Nat→Nat→K)(x f g v w:Nat→K)(d:K)(p q r:Nat)
 (hx:dot js (A r) x=0)
 (hf:dot js (A r) f=d*δ r p)
 (hg:dot js (A r) g=d*δ r q):
 dot js (update A p q v w r) (kernelUpdate js x f g v w d)=0:=by
 unfold kernelUpdate
 dsimp only
 rw [dot_sub_right,dot_sub_right,dot_scale_right,dot_lin_sub,dot_lin_sub]
 rw [row_update_dot,hx,row_update_dot,hf,row_update_dot,hg]
 unfold det2
 grind
theorem kernel_free (js:List Nat)(x f g v w:Nat→K)(d:K)(j:Nat)(hf:f j=0)(hg:g j=0):
 kernelUpdate js x f g v w d j=det2 (d+dot js v f) (dot js v g) (dot js w f) (d+dot js w g)*x j:=by
 unfold kernelUpdate
 dsimp only
 rw [hf,hg]
 grind
#print axioms dot_lin_sub
#print axioms row_update_dot
#print axioms kernel_update
#print axioms kernel_free
end D6RankTwoKernelCore
