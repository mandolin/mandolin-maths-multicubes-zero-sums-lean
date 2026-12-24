import D5CubicCompResidue
namespace D5QuadCompCoeffs
open Polynomial D5CubicLinearSplit D5CubicCompResidue
variable {R:Type*}[CommRing R][Nontrivial R]

noncomputable def linP (r a:R):Polynomial R:=C r+C a*X

theorem repr (α:R)(x:AdjoinRoot (compQ α)):
    ∃ r a:R,x=AdjoinRoot.mk (compQ α) (linP r a):=by
  let P:=compQ α
  have hm:P.Monic:=compQ_monic α
  have hn:P.natDegree=2:=by unfold P compQ;compute_degree!
  have hne:P≠1:=by intro h;rw [h,natDegree_one] at hn;omega
  obtain ⟨g,rfl⟩:=AdjoinRoot.mk_surjective x
  let q:=g %ₘ P
  have hd:q.natDegree<2:=by rw [←hn];exact natDegree_modByMonic_lt g hm hne
  have hq:q=linP (q.coeff 0) (q.coeff 1):=by
    ext n
    by_cases h0:n=0
    · subst n;simp [linP]
    by_cases h1:n=1
    · subst n;simp [linP,coeff_add,coeff_C_mul,coeff_X]
    have hN:2≤n:=by omega
    have hz:q.coeff n=0:=coeff_eq_zero_of_natDegree_lt (by omega)
    simp [linP,hz,coeff_add,coeff_C,coeff_C_mul,coeff_X,h0,h1,Ne.symm h1]
  refine ⟨q.coeff 0,q.coeff 1,?_⟩
  rw [←hq]
  have H:=AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk P g)
  rw [AdjoinRoot.modByMonicHom_mk] at H
  exact H.symm

theorem lin_mk_inj (α r a x y:R)
    (H:AdjoinRoot.mk (compQ α) (linP r a)=AdjoinRoot.mk (compQ α) (linP x y)):
    r=x ∧ a=y:=by
  let g:=linP r a-linP x y
  have hG:AdjoinRoot.mk (compQ α) g=0:=by simp [g,H]
  have hd:g.natDegree≤1:=by unfold g linP;compute_degree!
  have hD:(compQ α).natDegree=2:=by unfold compQ;compute_degree!
  have hg:g=0:=by
    by_contra hh
    exact (AdjoinRoot.mk_ne_zero_of_natDegree_lt (compQ_monic α) hh (hD ▸ Nat.lt_of_le_of_lt hd (by decide))) hG
  have hF:linP r a=linP x y:=sub_eq_zero.mp hg
  exact ⟨by simpa [linP,coeff_C_mul,coeff_X] using congrArg (fun f:Polynomial R=>f.coeff 0) hF,
    by simpa [linP,coeff_C_mul,coeff_X] using congrArg (fun f:Polynomial R=>f.coeff 1) hF⟩

theorem lin_mul (α r a x y:R):
    AdjoinRoot.mk (compQ α) (linP r a)*AdjoinRoot.mk (compQ α) (linP x y)=
      AdjoinRoot.mk (compQ α) (linP (r*x-α^2*a*y) (r*y+a*x-α*a*y)):=by
  rw [←map_mul,AdjoinRoot.mk_eq_mk]
  refine ⟨C (a*y),?_⟩
  simp only [linP,compQ,map_mul,map_add,map_sub,map_pow]
  ring

theorem comp_norm_coeffs (α A C0 Z r a s b:R)
    (H:(AdjoinRoot.mk (compQ α) (linP r a))^2+
      AdjoinRoot.of (compQ α) A*(AdjoinRoot.mk (compQ α) (linP s b))^2=
      AdjoinRoot.mk (compQ α) (C C0*(C Z-X))):
    r^2-α^2*a^2+A*(s^2-α^2*b^2)=C0*Z ∧
    2*r*a-α*a^2+A*(2*s*b-α*b^2)= -C0:=by
  rw [pow_two,pow_two,lin_mul,lin_mul] at H
  change AdjoinRoot.mk (compQ α) _+AdjoinRoot.mk (compQ α) (C A)*AdjoinRoot.mk (compQ α) _=AdjoinRoot.mk (compQ α) _ at H
  simp only [←map_mul,←map_add] at H
  have hL:linP (r*r-α^2*a*a) (r*a+a*r-α*a*a)+
      C A*linP (s*s-α^2*b*b) (s*b+b*s-α*b*b)=
      linP (r^2-α^2*a^2+A*(s^2-α^2*b^2)) (2*r*a-α*a^2+A*(2*s*b-α*b^2)):=by
    simp only [linP,map_mul,map_add,map_sub,map_pow,map_ofNat]
    ring
  have hR:C C0*(C Z-X)=linP (C0*Z) (-C0):=by simp only [linP,map_mul,map_neg];ring
  rw [hL,hR] at H
  exact lin_mk_inj _ _ _ _ _ H

#print axioms repr
#print axioms lin_mk_inj
#print axioms lin_mul
#print axioms comp_norm_coeffs
end D5QuadCompCoeffs
