import D5FiveOpenLNonzero
import D5FiveOpenCubicConstant
import D5FiveOpenDegree
namespace D5FiveOpenNonconstancy
open D5FiveOpenCubicConstant D5FiveOpenSecant D5FiveOpenRankBase D5FiveOpenLinear D5FiveOpenLNonzero D5FiveOpenDegree Polynomial
theorem two_triple_orthogonal (r s t p q z:ℚ)(hr:r≠0):
    ∃ a b c:ℚ,(a≠0∨b≠0∨c≠0)∧a*r+b*s+c*t=0∧a*p+b*q+c*z=0:=by
  let a:=s*z-t*q
  let b:=t*p-r*z
  let c:=r*q-s*p
  by_cases E:a≠0∨b≠0∨c≠0
  · exact ⟨a,b,c,E,by dsimp [a,b,c];ring,by dsimp [a,b,c];ring⟩
  · push_neg at E
    refine ⟨-s,r,0,Or.inr (Or.inl hr),by ring,?_⟩
    dsimp [c] at E
    linear_combination E.2.2

theorem norm_nonzero (P:Fin 5→ℚ)(hP:∃ i,P i≠0):normP P≠0:=by
  intro E
  let u:=L 0 (YP P)
  let v:=L 1 (YP P)
  let z:=YP P 4
  have hu:u≠0:=L_nonzero P hP 0
  have hv:v≠0:=L_nonzero P hP 1
  have H:u^3+v^3+4*z^3=0:=E
  obtain ⟨d,hd,r,s,t,hr,hs,hU,hV,hZ⟩:=common_polynomial_factor u v z hu hv H
  obtain ⟨a,b,c,hn,h1,h2⟩:=two_triple_orthogonal r s t (L 0 P) (L 1 P) (P 4) hr
  have HY:C a*u+C b*v+C c*z=0:=by
    rw [hU,hV,hZ]
    calc
      _ = d*C (a*r+b*s+c*t):=by rw [map_add,map_add,map_mul,map_mul,map_mul];ring
      _ = 0:=by rw [h1,map_zero,mul_zero]
  have HP:C a*L 0 (PP P)+C b*L 1 (PP P)+C c*PP P 4=0:=by
    have EX:L 0 (PP P)=C (L 0 P):=by change C (P 0)+C (P 1)=C (P 0+P 1);rw [map_add]
    have EY:L 1 (PP P)=C (L 1 P):=by change C (P 2)+C (P 3)=C (P 2+P 3);rw [map_add]
    rw [EX,EY]
    change C a*C (L 0 P)+C b*C (L 1 P)+C c*C (P 4)=0
    rw [←map_mul,←map_mul,←map_mul,←map_add,←map_add,h2,map_zero]
  let w:Fin 5→ℚ:=![a,a,b,b,c]
  have hwn:∃ i,w i≠0:=by
    rcases hn with H|H|H
    · exact ⟨0,H⟩
    · exact ⟨2,H⟩
    · exact ⟨4,H⟩
  have HAn:C a*L 0 AP+C b*L 1 AP+C c*AP 4≠0:=by
    intro H0
    apply actual_A_independent w hwn
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    change C a*AP 0+(C a*AP 1+(C b*AP 2+(C b*AP 3+(C c*AP 4+0))))=0
    change C a*(AP 0+AP 1)+C b*(AP 2+AP 3)+C c*AP 4=0 at H0
    linear_combination H0
  have E1:C a*u+C b*v+C c*z=B AP (PP P)*(C a*L 0 (PP P)+C b*L 1 (PP P)+C c*PP P 4)-
      B (PP P) AP*(C a*L 0 AP+C b*L 1 AP+C c*AP 4):=by
    dsimp [u,v,z,YP]
    rw [L_T,L_T]
    unfold T
    ring
  rw [HP,mul_zero,zero_sub,HY] at E1
  exact mul_ne_zero (BPA_nonzero P hP) HAn (neg_eq_zero.mp E1.symm)

theorem guard_nonzero (P:Fin 5→ℚ)(hP:∃ i,P i≠0):D5FiveOpenDegree.guard P≠0:=by
  unfold D5FiveOpenDegree.guard
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (BAP_nonzero P hP) (L_nonzero P hP 0)) (L_nonzero P hP 1)) (L_nonzero P hP 2)) (L_nonzero P hP 3)) (norm_nonzero P hP)
#print axioms two_triple_orthogonal
#print axioms norm_nonzero
#print axioms guard_nonzero
end D5FiveOpenNonconstancy
