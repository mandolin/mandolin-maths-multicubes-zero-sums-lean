import D5ActualHasseFactors
namespace D5HasseSeedCoeffs
open Polynomial QuadraticAlgebra D5SixNormBridge D5NormCoeffExact D5PhasePolynomial
open D5ActualGuard D5PhaseReplay D5GeneralCubicRepr D5ActualHasseFactors D5OuterLocalBridge D5ResidueCubic
variable {K:Type*}[Field K]

theorem six_repr (d A:K)(v:Six d A):∃ w:Tri A,mkSix d A (triCoords A w)=v:=by
  obtain ⟨r,a,e,hr⟩:=cubic_repr d v.re
  obtain ⟨g,b,s,hs⟩:=cubic_repr d v.im
  let w:Tri A:=![⟨r,g⟩,⟨a,b⟩,⟨e,s⟩]
  refine ⟨w,?_⟩
  ext
  · exact hr.symm
  · exact hs.symm

theorem actual_factor_seed (d A C0 Z:K)(hd:d≠0)(h3:(3:K)≠0)
    (h:∀ f:Polynomial K,Irreducible f→f.Monic→f∣cub d→
      ∃ a b:AdjoinRoot f,a^2+AdjoinRoot.mk f (C A)*b^2=AdjoinRoot.mk f (C C0*(C Z-X))):
    ∃ w:Tri A,mkSix d A (triCoords A w)*star (mkSix d A (triCoords A w))=beta d A C0 Z:=by
  obtain ⟨v,hv⟩:=actual_factor_norm d A C0 Z hd h3 h
  obtain ⟨w,hw⟩:=six_repr d A v
  exact ⟨w,by rw [hw,hv]⟩

#print axioms six_repr
#print axioms actual_factor_seed
end D5HasseSeedCoeffs

