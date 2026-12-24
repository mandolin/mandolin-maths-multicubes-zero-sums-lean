import D5CompanionRemaining
import D5QuadCompCoeffs
namespace D5ActualOneRemaining
open Polynomial D5NormCoeffExact D5SixNormBridge D5OuterLocalBridge D5ActualHasseCRT D5ResidueCubic
open D5CubicLinearSplit D5QuadCompCoeffs D5CompanionRemaining
variable {K:Type*}[Field K]

/-- Actual degree-one remaining component lemma: a genuine companion
    witness alone is sufficient, using the actual conic and precise
    norm, even if the remaining linear beta is a nonunit over Zp. -/
theorem actual_companion_recovers_beta (d α A C0 Z h k:K)(hα:α^3=d)(ha:α≠0)(h3:(3:K)≠0)
    (hc:C0≠0)(hz:Z^3-d≠0)(hH:h^2+A*k^2=C0*(Z^3-d))
    (hcomp:∃ a b:AdjoinRoot (compQ α),a^2+AdjoinRoot.of (compQ α) A*b^2=
      AdjoinRoot.mk (compQ α) (C C0*(C Z-X))):
    ∃ w:Six d A,w*star w=beta d A C0 Z:=by
  have HComp:=hcomp
  obtain ⟨v,s,hs⟩:=hcomp
  obtain ⟨r,a,hr⟩:=repr α v
  obtain ⟨g,b,hg⟩:=repr α s
  rw [hr,hg] at hs
  obtain ⟨h0,h1⟩:=comp_norm_coeffs _ _ _ _ _ _ _ _ hs
  have hH':h^2+A*k^2=C0*(Z^3-α^3):=by rw [hα];exact hH
  have hz':Z^3-α^3≠0:=by rw [hα];exact hz
  obtain ⟨x,y,hy⟩:=remaining_linear α A C0 Z h k r a g b hc hz' hH' h0 h1
  let f:Fin 2→Polynomial K:=![lin α,compQ α]
  have hp:∏ i,f i=cub d:=by
    rw [Fin.prod_univ_two]
    change lin α*compQ α=cub d
    exact (cubic_factor d α hα).symm
  have hU:IsUnit (3*α^2):=isUnit_iff_ne_zero.mpr (mul_ne_zero h3 (pow_ne_zero _ ha))
  have hcp:Pairwise fun i j=>IsCoprime (f i) (f j):=by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact cubic_linear_coprime α hU
    · exact (cubic_linear_coprime α hU).symm
    · exact (hij rfl).elim
  apply norm_CRT d A C0 Z f hp hcp
  intro i
  fin_cases i
  · have H:AdjoinRoot.root (lin α)=AdjoinRoot.of (lin α) α:=by
      have E:=AdjoinRoot.eval₂_root (lin α)
      change ((X:Polynomial K)-C α).eval₂ (AdjoinRoot.of (lin α)) (AdjoinRoot.root (lin α))=0 at E
      rw [eval₂_sub,eval₂_X,eval₂_C] at E
      exact sub_eq_zero.mp E
    let e:=AdjoinRoot.of (lin α)
    have HH:∃ u v:AdjoinRoot (lin α),u^2+AdjoinRoot.mk (lin α) (C A)*v^2=AdjoinRoot.mk (lin α) (C C0*(C Z-X)):=by
      refine ⟨e x,e y,?_⟩
      rw [map_mul (AdjoinRoot.mk (lin α)),map_sub (AdjoinRoot.mk (lin α)),AdjoinRoot.mk_C,AdjoinRoot.mk_C,AdjoinRoot.mk_C]
      rw [show AdjoinRoot.mk (lin α) X=AdjoinRoot.root (lin α) from rfl,H]
      simp only [e,←map_pow,←map_mul,←map_add,←map_sub,hy]
    exact HH
  · exact HComp

#print axioms actual_companion_recovers_beta
end D5ActualOneRemaining

