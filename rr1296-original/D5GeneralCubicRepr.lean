import D5CayleyOneBadDerivative
import D5CubicCompResidue
import D5CayleyActual
import D5CubicCRTNorm
namespace D5GeneralCubicRepr
open Polynomial D5ActualNormLift D5PadicResidue D5ActualPadicNorm D5ResidueCubic D5NormCoefficient
variable {R:Type*}[CommRing R][Nontrivial R]

/-- Every actual element of the monic cubic AdjoinRoot has a genuine
    coefficient triple in the original integral algebra. -/
theorem cubic_repr (d:R)(y:AdjoinRoot (D5NormCoeffExact.cubicP d)):
    ∃ r a e:R, y=AdjoinRoot.mk (D5NormCoeffExact.cubicP d) (C r+C a*X+C e*X^2) := by
  let f:=D5NormCoeffExact.cubicP d
  have hm:f.Monic:=monic_X_pow_sub_C d (by decide)
  have hn:f.natDegree=3:=by unfold f D5NormCoeffExact.cubicP; compute_degree!
  have hne:f≠1:=by
    intro h
    rw [h,natDegree_one] at hn
    omega
  obtain ⟨g,rfl⟩:=AdjoinRoot.mk_surjective y
  let q:=g %ₘ f
  have hd:q.natDegree<3:=by
    rw [←hn]
    exact natDegree_modByMonic_lt g hm hne
  have hq:q=C (q.coeff 0)+C (q.coeff 1)*X+C (q.coeff 2)*X^2:=by
    ext n
    by_cases h0:n=0
    · subst n; simp
    by_cases h1:n=1
    · subst n; simp [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
    by_cases h2:n=2
    · subst n; simp [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
    have hn:3≤n:=by omega
    have hzero:q.coeff n=0:=coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [hzero,coeff_add,coeff_C,coeff_C_mul,coeff_X_pow,coeff_X]
    simp [h0,h1,h2,Ne.symm h1,Ne.symm h2]
  refine ⟨q.coeff 0,q.coeff 1,q.coeff 2,?_⟩
  rw [←hq]
  have H:=AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk f g)
  rw [AdjoinRoot.modByMonicHom_mk] at H
  exact H.symm

open D5CayleyDegree D5CayleyActual D5CayleyOneBadDerivative D5CayleyFiniteGrid D5CubicResidueNorm
open D5NormCoeffExact

variable {K:Type*}[Field K][Fintype K]

theorem bad_root_eval (α A C0:K)(r s:Tri K)
    (hAn:∀ x y:K,x^2+A*y^2=0→x=0∧y=0)
    (h0:r.r^2+2*α^3*r.a*r.e+A*(s.r^2+2*α^3*s.a*s.e)=C0*α)
    (h1:2*r.r*r.a+α^3*r.e^2+A*(2*s.r*s.a+α^3*s.e^2)= -C0)
    (h2:r.a^2+2*r.r*r.e+A*(s.a^2+2*s.r*s.e)=0):
    r.r+α*r.a+α^2*r.e=0 ∧ s.r+α*s.a+α^2*s.e=0:=by
  apply hAn
  linear_combination h0+α*h1+α^2*h2

/-- Same selected residue pair in the actual β-nonunit cubic quotient.
    Anisotropy forces its bad-root component zero; Δ is nonzero. -/
theorem residue_one_bad_delta (α A C0:K)
    (hα:α≠0)(hA:A≠0)(hC:C0≠0)(h2:(2:K)≠0)(h3:(3:K)≠0)
    (hAn:∀ x y:K,x^2+A*y^2=0→x=0∧y=0)
    (hcard:18<Fintype.card K):
    ∃ r s:Tri K,delta r s≠0 ∧
      r.r+α*r.a+α^2*r.e=0 ∧ s.r+α*s.a+α^2*s.e=0 ∧
      r.r^2+2*α^3*r.a*r.e+A*(s.r^2+2*α^3*s.a*s.e)=C0*α ∧
      2*r.r*r.a+α^3*r.e^2+A*(2*s.r*s.a+α^3*s.e^2)= -C0 ∧
      r.a^2+2*r.r*r.e+A*(s.a^2+2*s.r*s.e)=0:=by
  obtain ⟨f,g,H⟩:=actual_cubic_residue_norm (α^3) A (pow_ne_zero _ hα) hA h2 h3 (C C0*(C α-X))
  let f':AdjoinRoot (cubicP (α^3)):=f
  let g':AdjoinRoot (cubicP (α^3)):=g
  have H':f'^2+AdjoinRoot.of (cubicP (α^3)) A*g'^2=
      AdjoinRoot.of (cubicP (α^3)) C0*(AdjoinRoot.of (cubicP (α^3)) α-AdjoinRoot.root (cubicP (α^3))) :=by
    calc
      _=AdjoinRoot.mk (cubicP (α^3)) (C C0*(C α-X)):=H
      _=_:=by rw [map_mul,map_sub];rfl
  obtain ⟨r0,r1,r2,hr⟩:=cubic_repr (α^3) f'
  obtain ⟨s0,s1,s2,hs⟩:=cubic_repr (α^3) g'
  rw [hr,hs] at H'
  let r:Tri K:=⟨r0,r1,r2⟩
  let s:Tri K:=⟨s0,s1,s2⟩
  have hW:(mkTri (α^3) r)^2+AdjoinRoot.of (cubicP (α^3)) A*(mkTri (α^3) s)^2=
      AdjoinRoot.of (cubicP (α^3)) C0*(AdjoinRoot.of (cubicP (α^3)) α-AdjoinRoot.root (cubicP (α^3))) := H'
  have coef (v w:Tri K)
      (H:(mkTri (α^3) v)^2+AdjoinRoot.of (cubicP (α^3)) A*(mkTri (α^3) w)^2=
      AdjoinRoot.of (cubicP (α^3)) C0*(AdjoinRoot.of (cubicP (α^3)) α-AdjoinRoot.root (cubicP (α^3)))) :
      v.r^2+2*α^3*v.a*v.e+A*(w.r^2+2*α^3*w.a*w.e)=C0*α ∧
      2*v.r*v.a+α^3*v.e^2+A*(2*w.r*w.a+α^3*w.e^2)= -C0 ∧
      v.a^2+2*v.r*v.e+A*(w.a^2+2*w.r*w.e)=0:=by
    have HH:AdjoinRoot.of (cubicP (α^3)) 1*(AdjoinRoot.mk (cubicP (α^3)) (quad v.r v.a v.e))^2+
      AdjoinRoot.of (cubicP (α^3)) A*(AdjoinRoot.mk (cubicP (α^3)) (quad w.r w.a w.e))^2=
      AdjoinRoot.of (cubicP (α^3)) C0*(AdjoinRoot.of (cubicP (α^3)) α-AdjoinRoot.root (cubicP (α^3))) :=by
      simpa only [map_one,one_mul,mkTri] using H
    obtain ⟨H0,H1,H2⟩:=actual_norm_coeffs _ _ _ _ _ _ _ _ _ _ _ HH
    refine ⟨?_,?_,?_⟩ <;> simp only [one_mul] at H0 H1 H2 <;>
      first | linear_combination H0 | linear_combination H1 | linear_combination H2
  obtain ⟨H0,H1,H2⟩:=coef r s hW
  obtain ⟨hr0,hs0⟩:=bad_root_eval α A C0 r s hAn H0 H1 H2
  have Hnz:=one_bad_nonzero α A C0 r s hα h2 h3 hC hAn hr0 hs0 H1 H2
  obtain ⟨L,hL⟩:=actual_good_L (α^3) A r s hcard Hnz
  obtain ⟨r',s',hD,hW'⟩:=bad_unit_works (α^3) A r s L (isUnit_iff_ne_zero.mpr hL)
  rw [hW] at hW'
  obtain ⟨J0,J1,J2⟩:=coef r' s' hW'
  obtain ⟨hr',hs'⟩:=bad_root_eval α A C0 r' s' hAn J0 J1 J2
  exact ⟨r',s',isUnit_iff_ne_zero.mp hD,hr',hs',J0,J1,J2⟩

theorem comp_project (α A C0:K)(r s:Tri K)
    (h0:r.r^2+2*α^3*r.a*r.e+A*(s.r^2+2*α^3*s.a*s.e)=C0*α)
    (h1:2*r.r*r.a+α^3*r.e^2+A*(2*s.r*s.a+α^3*s.e^2)= -C0)
    (h2:r.a^2+2*r.r*r.e+A*(s.a^2+2*s.r*s.e)=0):
    let x:=r.r-α^2*r.e
    let y:=r.a-α*r.e
    let z:=s.r-α^2*s.e
    let w:=s.a-α*s.e
    x^2-α^2*y^2+A*(z^2-α^2*w^2)=C0*α ∧
    2*x*y-α*y^2+A*(2*z*w-α*w^2)= -C0:=by
  dsimp
  constructor
  · linear_combination h0-α^2*h2
  · linear_combination h1-α*h2

#print axioms cubic_repr
#print axioms bad_root_eval
#print axioms residue_one_bad_delta
#print axioms comp_project
end D5GeneralCubicRepr
