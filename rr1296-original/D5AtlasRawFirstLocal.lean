import D5AtlasRawFirstBoxes
import Mathlib.Algebra.Polynomial.Roots
namespace D5AtlasRawFirstLocal
noncomputable section
open Polynomial D5AtlasRawFirstBoxes D5AtlasRawAxes
variable {K:Type*}[Field K]
def ap (x y w l:K):K[X]:=dp (x+y) (w+l)*C (y+l)+jp (x+y) (w+l) x y w l*(Polynomial.X+1)
def qp (x y w l:K):K[X]:=dp (x+y) (w+l)*C (x-w)-jp (x+y) (w+l) x y w l*(Polynomial.X-1)

theorem A_or_X_nonzero (x y w l:K)(h2:(2:K)≠0)
    (h:(x+y)*(x-y)≠0∨(w+l)*(w-l)≠0):
    ap x y w l≠0∨qp x y w l≠0:=by
  by_contra! E
  apply guard_nonzero (x+y) (w+l) x y w l h2 h
  · have H:ap x y w l+qp x y w l=0:=by rw [E.1,E.2,zero_add]
    unfold ap qp at H
    simp only [map_add,map_sub,map_mul,map_ofNat] at H ⊢
    linear_combination -H
  · have H:ap x y w l-qp x y w l=0:=by rw [E.1,E.2,sub_self]
    unfold ap qp at H
    simp only [map_add,map_sub,map_mul,map_ofNat] at H ⊢
    linear_combination -H

theorem dp_cap (u v:K): (dp u v).natDegree≤2:=by
  unfold dp
  have H:(C u*Polynomial.X^2:K[X]).natDegree≤2:=le_trans natDegree_mul_le (by simp only [natDegree_C,natDegree_X,natDegree_X_pow];omega)
  have H0:(C v:K[X]).natDegree≤2:=by simp only [natDegree_C];omega
  simpa only [max_self] using natDegree_add_le_of_le H H0
theorem jp_cap (u v x y w l:K): (jp u v x y w l).natDegree≤1:=by
  unfold jp
  have H:(C (u*(x-y))*Polynomial.X:K[X]).natDegree≤1:=le_trans natDegree_mul_le (by simp only [natDegree_C,natDegree_X,natDegree_X_pow];omega)
  have H0:(C (v*(w-l)):K[X]).natDegree≤1:=by simp only [natDegree_C];omega
  simpa only [max_self] using natDegree_add_le_of_le H H0
theorem bp_cap (u v x y w l:K): (bp u v x y w l).natDegree≤2:=by
  unfold bp
  have H:(C (u*(y+w))*Polynomial.X^2:K[X]).natDegree≤2:=le_trans natDegree_mul_le (by simp only [natDegree_C,natDegree_X,natDegree_X_pow];omega)
  have H1:(C (u*(x-y)+v*(w-l))*Polynomial.X:K[X]).natDegree≤2:=le_trans natDegree_mul_le (by simp only [natDegree_C,natDegree_X,natDegree_X_pow];omega)
  have H2:(C (v*(x+l)):K[X]).natDegree≤2:=by simp only [natDegree_C];omega
  have H3:(C (u*(y+w))*Polynomial.X^2-C (u*(x-y)+v*(w-l))*Polynomial.X:K[X]).natDegree≤2:=by simpa only [max_self] using natDegree_sub_le_of_le H H1
  simpa only [max_self] using natDegree_add_le_of_le H3 H2
theorem ap_cap (x y w l:K): (ap x y w l).natDegree≤2:=by
  unfold ap
  have A:(dp (x+y) (w+l)*C (y+l)).natDegree≤2:=le_trans natDegree_mul_le (by simpa using dp_cap (x+y) (w+l))
  have H:(Polynomial.X+1:K[X]).natDegree≤1:=by simpa only [max_self] using natDegree_add_le_of_le (p:=Polynomial.X) (q:=(1:K[X])) (m:=1) (n:=1) (by simp) (by simp)
  have B:(jp (x+y) (w+l) x y w l*(Polynomial.X+1)).natDegree≤2:=le_trans natDegree_mul_le (by have E:=jp_cap (x+y) (w+l) x y w l;omega)
  simpa only [max_self] using natDegree_add_le_of_le A B
theorem qp_cap (x y w l:K): (qp x y w l).natDegree≤2:=by
  unfold qp
  have A:(dp (x+y) (w+l)*C (x-w)).natDegree≤2:=le_trans natDegree_mul_le (by simpa using dp_cap (x+y) (w+l))
  have H:(Polynomial.X-1:K[X]).natDegree≤1:=by simpa only [max_self] using natDegree_sub_le_of_le (p:=Polynomial.X) (q:=(1:K[X])) (m:=1) (n:=1) (by simp) (by simp)
  have B:(jp (x+y) (w+l) x y w l*(Polynomial.X-1)).natDegree≤2:=le_trans natDegree_mul_le (by have E:=jp_cap (x+y) (w+l) x y w l;omega)
  simpa only [max_self] using natDegree_sub_le_of_le A B
/-- Actual original first raw same-target local box, on b=1,
    for every finite field of cardinality >6 and outside E1/E2/E3. -/
theorem first_box [Fintype K] (x y w l z:K)(hcard:6<Fintype.card K)(h2:(2:K)≠0)
    (h1:x+y≠0∨w+l≠0)
    (hE2:(x+y)*(y+w)≠0∨(x+y)*(x-y)+(w+l)*(w-l)≠0∨(w+l)*(x+l)≠0)
    (h3:(x+y)*(x-y)≠0∨(w+l)*(w-l)≠0):
    ∃ a:K,let P:Fin 5→K:=![x,y,w,l,z]
      let Q:=rawFirst P a 1
      rawD P a 1≠0 ∧ Q 0+Q 2≠0 ∧ (Q 1+Q 3≠0∨Q 0-Q 2≠0):=by
  let d:=dp (x+y) (w+l)
  let b:=bp (x+y) (w+l) x y w l
  have hd:d≠0:=D_nonzero _ _ h1
  have hb:b≠0:=B_nonzero _ _ _ _ _ _ hE2
  have hdc:d.natDegree≤2:=dp_cap _ _
  have hbc:b.natDegree≤2:=bp_cap _ _ _ _ _ _
  obtain ⟨f,hf,hfc,H⟩:∃ f:K[X],f≠0∧f.natDegree≤2∧(f=ap x y w l∨f=qp x y w l):=by
    rcases A_or_X_nonzero x y w l h2 h3 with ha|hx
    · exact ⟨ap x y w l,ha,ap_cap _ _ _ _,Or.inl rfl⟩
    · exact ⟨qp x y w l,hx,qp_cap _ _ _ _,Or.inr rfl⟩
  have hdeg:(d*b*f).natDegree≤6:=le_trans natDegree_mul_le
    (by have hh:(d*b).natDegree≤d.natDegree+b.natDegree:=natDegree_mul_le;omega)
  obtain ⟨a,ha⟩:=Polynomial.exists_eval_ne_zero_of_natDegree_lt_card (d*b*f)
    (mul_ne_zero (mul_ne_zero hd hb) hf) (by rw [Cardinal.mk_fintype];exact_mod_cast (lt_of_le_of_lt hdeg hcard))
  simp only [eval_mul] at ha
  have haD:eval a d≠0:=fun h=>ha (by rw [h,zero_mul,zero_mul])
  have haB:eval a b≠0:=fun h=>ha (by rw [h,mul_zero,zero_mul])
  have haF:eval a f≠0:=fun h=>ha (by rw [h,mul_zero])
  refine ⟨a,?_,?_,?_⟩
  · simpa [d,dp,rawD] using haD
  · intro E
    apply haB
    simp only [b,bp,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
    simp [rawFirst,D5RayFirstGCDBox.Yscaled] at E
    linear_combination E
  · rcases H with rfl|rfl
    · left
      intro E
      apply haF
      simp only [ap,dp,jp,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_one]
      simp [rawFirst,D5RayFirstGCDBox.Yscaled] at E
      linear_combination E
    · right
      intro E
      apply haF
      simp only [qp,dp,jp,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_one]
      simp [rawFirst,D5RayFirstGCDBox.Yscaled] at E
      linear_combination E
#print axioms first_box
end
end D5AtlasRawFirstLocal

