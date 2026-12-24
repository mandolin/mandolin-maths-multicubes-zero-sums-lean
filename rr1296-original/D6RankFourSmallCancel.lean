import D6RankFourCore
import D6RankTwoKernelCore
namespace D6RankFourSmallCancel
open D6RankTwoCore D6RankTwoKernelCore D6RankFourCore
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
variable {K:Type}[Lean.Grind.CommRing K]
theorem delta_sym (r j:Nat): (δ r j:K)=δ j r:=by
 unfold δ
 by_cases h:r=j
 · subst j;rfl
 · simp [h,Ne.symm h]
theorem dot_zero (js:List Nat)(f:Nat→K):dot js f (fun _=>0)=0:=by
 have H:(fun _ : Nat=> (0:K))=(fun j=>0*f j):=by funext j;grind
 rw [H,dot_scale_right];grind
theorem old_left_action (js:List Nat)(hn:js.Nodup)(A C:Nat→Nat→K)(Z:Nat→K)(d:K)
 (hCA:∀r∈js,∀c∈js,dot js (C r) (fun j=>A j c)=d*δ r c)
 (r:Nat)(hr:r∈js):
 dot js (C r) (fun j=>dot js (A j) Z)=d*Z r:=by
 rw [←dot_assoc]
 have E:=dot_congr js (fun j=>dot js (C r) (fun k=>A k j)) Z (fun j=>d*δ r j) Z
   (fun j hj=>hCA r hr j hj) (fun j hj=>rfl)
 rw [E,dot_scale_left,dot_comm js (fun j=>δ r j) Z]
 have Q:(fun j :Nat=>(δ r j:K))=(fun j=>δ j r):=by funext j;exact delta_sym r j
 rw [Q,dot_delta js hn Z r hr]
theorem left_relation (js:List Nat)(hn:js.Nodup)(A C:Nat→Nat→K)(Z v w x y:Nat→K)
 (d:K)(p q s t:Nat)(hp:p∈js)(hq:q∈js)(hs:s∈js)(ht:t∈js)
 (hCA:∀r∈js,∀c∈js,dot js (C r) (fun j=>A j c)=d*δ r c)
 (hNew:∀r∈js,dot js (updateFour A p q s t v w x y r) Z=0)
 (r:Nat)(hr:r∈js):
 d*Z r=0-dot js v Z*C r p-dot js w Z*C r q-dot js x Z*C r s-dot js y Z*C r t:=by
 have E:∀j∈js,dot js (A j) Z=0-dot js v Z*δ j p-dot js w Z*δ j q-dot js x Z*δ j s-dot js y Z*δ j t:=by
   intro j hj
   have H:=hNew j hj
   unfold updateFour at H
   rw [row_update_dot,row_update_dot] at H
   grind
 have F:=dot_congr js (C r) (fun j=>dot js (A j) Z) (C r)
   (fun j=>0-dot js v Z*δ j p-dot js w Z*δ j q-dot js x Z*δ j s-dot js y Z*δ j t)
   (fun j hj=>rfl) E
 simp only [dot_sub_right,dot_scale_right] at F
 rw [old_left_action js hn A C Z d hCA r hr,dot_zero,
     dot_delta js hn (C r) p hp,dot_delta js hn (C r) q hq,dot_delta js hn (C r) s hs,dot_delta js hn (C r) t ht] at F
 exact F
theorem small_equation (js:List Nat)(C:Nat→Nat→K)(Z v w x y f:Nat→K)(d:K)(p q s t:Nat)
 (h:∀r∈js,d*Z r=0-dot js v Z*C r p-dot js w Z*C r q-dot js x Z*C r s-dot js y Z*C r t):
 d*dot js f Z + VC js f C p*dot js v Z+VC js f C q*dot js w Z+
 VC js f C s*dot js x Z+VC js f C t*dot js y Z=0:=by
 have E:=dot_congr js f (fun r=>d*Z r) f
   (fun r=>0-dot js v Z*C r p-dot js w Z*C r q-dot js x Z*C r s-dot js y Z*C r t)
   (fun j hj=>rfl) h
 simp only [dot_scale_right,dot_sub_right] at E
 rw [dot_zero] at E
 unfold VC
 grind
theorem four_row_eliminate (a b c d e f g h i j k l m n o p x y z w A B C D delta:K)
 (h0:a*x+b*y+c*z+d*w=0)(h1:e*x+f*y+g*z+h*w=0)
 (h2:i*x+j*y+k*z+l*w=0)(h3:m*x+n*y+o*z+p*w=0)
 (hA:A*a+B*e+C*i+D*m=delta)(hB:A*b+B*f+C*j+D*n=0)
 (hC:A*c+B*g+C*k+D*o=0)(hD:A*d+B*h+C*l+D*p=0):delta*x=0:=by
 calc
  delta*x=(A*a+B*e+C*i+D*m)*x+(A*b+B*f+C*j+D*n)*y+(A*c+B*g+C*k+D*o)*z+(A*d+B*h+C*l+D*p)*w:=by rw [hA,hB,hC,hD];grind
  _=A*(a*x+b*y+c*z+d*w)+B*(e*x+f*y+g*z+h*w)+C*(i*x+j*y+k*z+l*w)+D*(m*x+n*y+o*z+p*w):=by grind
  _=0:=by rw [h0,h1,h2,h3];grind
#print axioms old_left_action
#print axioms left_relation
#print axioms small_equation
#print axioms four_row_eliminate
end D6RankFourSmallCancel