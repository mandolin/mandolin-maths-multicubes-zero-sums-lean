import D6RankFourCore
import D6RankTwoKernelCore
namespace D6RankFourShortCore
open D6RankTwoCore D6RankTwoKernelCore D6RankFourCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
theorem kernel_of_four_short (js:List Nat)(A:Nat→Nat→K)(X Y f g h l v w x y:Nat→K)
 (p q s t r:Nat)(d a b:K)
 (hA:dot js (A r) X=0)
 (hf:dot js (A r) f=d*δ r p)
 (hg:dot js (A r) g=d*δ r q)
 (hh:dot js (A r) h=d*δ r s)
 (hl:dot js (A r) l=d*δ r t)
 (hcross:∀j∈js,(d*b)*Y j=(d*a)*X j-(b*dot js v Y)*f j-(b*dot js w Y)*g j-(b*dot js x Y)*h j-(b*dot js y Y)*l j)
 (hcancel:∀z:K,(d*b)*z=0→z=0):
 dot js (updateFour A p q s t v w x y r) Y=0:=by
 have H:=dot_congr js (A r) (fun j=>(d*b)*Y j) (A r)
   (fun j=>(d*a)*X j-(b*dot js v Y)*f j-(b*dot js w Y)*g j-(b*dot js x Y)*h j-(b*dot js y Y)*l j)
   (fun j hj=>rfl) hcross
 simp only [dot_scale_right,dot_sub_right] at H
 rw [hA,hf,hg,hh,hl] at H
 unfold updateFour
 rw [row_update_dot,row_update_dot]
 apply hcancel
 grind
#print axioms kernel_of_four_short
end D6RankFourShortCore