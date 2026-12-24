import D5AtlasRawDegreeExtension
import D5AtlasRawEGuard
import D5AtlasRawMUnit
namespace D5AtlasRawCommonFinite
open MvPolynomial QuadraticAlgebra D5PhasePolynomial D5SixNormBridge D5PhaseBaseChange
open D5AtlasRawDegree D5AtlasRawDegreeEval D5AtlasRawDegreeExtension D5AtlasRawEGuard D5AtlasRawPhysicalCover D5AtlasRawMUnit
variable {K L:Type*}[Field K][Field L]
/-- Once the actual splitting field has distinct cubic and quadratic
    roots and the original fixed phase constants are units, one
    actual six-coordinate point in the ORIGINAL finite field
    simultaneously has m,e nonzero and invertible δ. -/
theorem actual_common_good [Fintype K](f:K→+*L)(d A:K)(w:D5PhasePolynomial.Tri A)(eta:Q A)
    (j r s t:L)(hsum:r+s+t=0)(hpair:r*s+r*t+s*t=0)
    (hr:r^3=f d)(hs:s^3=f d)(ht:t^3=f d)(hj:j^2= -(f A))
    (hj0:j≠0)(h2:(2:L)≠0)(h3:(3:L)≠0)
    (h1:s-r≠0)(htr:t-r≠0)(hts:t-s≠0)
    (he:QuadraticAlgebra.norm (Qmap f A eta)≠0)
    (hplus:∀ i,fixedPlus (f A) j r s t (Tmap f A w) (Qmap f A eta) i≠0)
    (hcard:9<Fintype.card K):
    ∃ x:Fin 6→K,QuadraticAlgebra.norm (lambdaPoly d A eta x)≠0∧
      (wPoly d A w eta x 2).re≠0∧IsUnit (D5ActualGuard.mkSix d A x):=by
  obtain ⟨y,hm,he'⟩:=actual_m_e_nonzero (f d) (f A) j r s t hsum hpair hr hs ht hj hj0 h2 h3 h1 htr hts
    (Tmap f A w) (Qmap f A eta) he hplus
  let g:=mP d A eta*eP d A w eta
  have hG:g≠0:=by
    intro E
    have H:=congrArg (fun p:P K=>MvPolynomial.eval y (MvPolynomial.map f p)) E
    simp only [g,map_mul,map_e,map_m,map_zero,actual_m,actual_e] at H
    exact mul_ne_zero hm he' H
  have hd:g.totalDegree≤9:=common_good_degree d A w eta
  obtain ⟨x,hx⟩:=D5CayleyFiniteGrid.finite_grid_nonzero 6 g hG (lt_of_le_of_lt hd hcard)
  simp only [g,map_mul,actual_m,actual_e] at hx
  have Hm:QuadraticAlgebra.norm (lambdaPoly d A eta x)≠0:=fun E=>hx (by rw [E,zero_mul])
  have He:(wPoly d A w eta x 2).re≠0:=fun E=>hx (by rw [E,mul_zero])
  exact ⟨x,Hm,He,m_unit d A eta x Hm⟩
#print axioms actual_common_good
end D5AtlasRawCommonFinite

