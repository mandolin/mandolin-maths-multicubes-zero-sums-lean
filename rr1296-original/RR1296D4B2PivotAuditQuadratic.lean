import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
namespace RR1296D4B2PivotAuditQuadratic
instance pFact:Fact (Nat.Prime 100049):=⟨by norm_num⟩
abbrev F:=ZMod 100049
set_option maxHeartbeats 1000000
lemma cubeRoot_one (z:F)(h:z^3=1):z=1:=by
 have hn:z≠0:=by intro hz;subst z;norm_num at h
 have hp:=ZMod.pow_card_sub_one_eq_one hn
 have he:100049-1=3*33349+1:=by decide
 rw [he,pow_succ,pow_mul,h,one_pow,one_mul] at hp
 exact hp
lemma omegaPolynomial_nonzero (z:F):z^2+z+1≠0:=by
 intro h
 have hc:z^3=1:=by linear_combination h*(z-1)
 have hz:=cubeRoot_one z hc
 subst z
 norm_num at h
 exact (by decide : (3:F)≠0) h
lemma quadratic_norm_nonzero (x y:F)(h:x≠0∨y≠0):x^2-x*y+y^2≠0:=by
 intro hn
 by_cases hy:y=0
 · subst y
   simp at hn
   exact h.elim (fun hx=>hx hn) (fun h=>h rfl)
 · have H:(-x/y)^2+(-x/y)+1=0:=by
    field_simp [hy]
    linear_combination hn
   exact (omegaPolynomial_nonzero _) H
lemma quadratic_inverse_pair (x y:F)(h:x≠0∨y≠0):
 let d:=x^2-x*y+y^2
 let a:=(x-y)/d
 let b:=-y/d
 x*a-y*b=1 ∧ x*b+y*a-y*b=0:=by
 dsimp only
 have hn:=quadratic_norm_nonzero x y h
 let d:=x^2-x*y+y^2
 have hd:d≠0:=hn
 change x*((x-y)/d)-y*(-y/d)=1 ∧ x*(-y/d)+y*((x-y)/d)-y*(-y/d)=0
 constructor
 · calc
    _=(x*(x-y)-y*(-y))/d:=by ring
    _=d/d:=by congr 1;dsimp [d];ring
    _=1:=div_self hd
 · ring
#print axioms cubeRoot_one
#print axioms omegaPolynomial_nonzero
#print axioms quadratic_norm_nonzero
#print axioms quadratic_inverse_pair
end RR1296D4B2PivotAuditQuadratic






