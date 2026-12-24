import D5AtlasRawPhysicalCover
namespace D5AtlasRawEGuard
open QuadraticAlgebra D5PhasePolynomial D5AtlasRawDeltaSplit D5AtlasRawPhysicalTorus D5AtlasRawPhysicalCover D5SixNormBridge
variable {K:Type*}[Field K]
/-- Three explicit nonzero values suffice; no appeal to
    unspecified generic torus nonvanishing. -/
theorem varies (c l:K)(h2:(2:K)≠0)(h3:(3:K)≠0):
    ∃ a:K,a≠0∧a+c/a≠l:=by
  by_contra! H
  have E1:=H 1 one_ne_zero
  have E2:=H (-1) (neg_ne_zero.mpr one_ne_zero)
  have E3:=H 2 h2
  simp at E1 E2
  have hc:c= -1:=by
    apply (mul_left_cancel₀ h2)
    linear_combination E1-E2
  have hl:l=0:=by rw [hc] at E1;linear_combination -E1
  rw [hc,hl] at E3
  field_simp at E3
  exact h3 (by linear_combination E3)

theorem actual_m_e_nonzero (d A j r s t:K)(hsum:r+s+t=0)(hpair:r*s+r*t+s*t=0)
    (hr:r^3=d)(hs:s^3=d)(ht:t^3=d)(hj:j^2= -A)
    (hj0:j≠0)(h2:(2:K)≠0)(h3:(3:K)≠0)
    (h1:s-r≠0)(htr:t-r≠0)(hts:t-s≠0)
    (w:Tri A)(eta:Q A)(he:QuadraticAlgebra.norm eta≠0)
    (hplus:∀ i,fixedPlus A j r s t w eta i≠0):
    ∃ x:Fin 6→K,QuadraticAlgebra.norm (lambdaPoly d A eta x)≠0∧(wPoly d A w eta x 2).re≠0:=by
  let c:Fin 3→K:=fun i=>(1/QuadraticAlgebra.norm eta)*fixedPlus A j r s t w eta i*fixedMinus A j r s t w eta i
  let l:=((t-r)*(1+c 1)-(t-s)*(0))/(s-r)
  -- Vary only the last plus coordinate; actual leading coefficient
  -- identity reduces the bad e=0 to one fixed scalar value.
  let v:=((t-r)*(1+c 1)-(t-r)*(1+c 0)+(s-r)*(1+c 0))/(s-r)
  obtain ⟨a,ha,haE⟩:=varies (c 2) v h2 h3
  let p:Fin 3→K:=![1,1,a]
  have hp:∀ i,p i≠0:=by intro i;fin_cases i <;> simp [p,ha]
  obtain ⟨x,hM,hW,hMinus⟩:=physical_cover d A j r s t hsum hpair hr hs ht hj hj0 h2 h1 htr hts w eta he hplus 1 one_ne_zero p hp
  let W:=wPoly d A w eta x
  have h0 (i:Fin 3):evalThree A j r s t W i=p i:=congrFun hW i
  have hN (i:Fin 3):evalThree A (-j) r s t W i=c i/p i:=by
    apply (mul_left_cancel₀ (hp i))
    rw [show p i*(c i/p i)=c i by rw [mul_comm,div_mul_cancel₀ _ (hp i)]]
    exact hMinus i
  have E:=leading_sum A j r s t W
  have E0:evalTri A r j W=1:=h0 0
  have E1:evalTri A s j W=1:=h0 1
  have E2:evalTri A t j W=a:=h0 2
  have N0:evalTri A r (-j) W=c 0:=by simpa [p,evalThree] using hN 0
  have N1:evalTri A s (-j) W=c 1:=by simpa [p,evalThree] using hN 1
  have N2:evalTri A t (-j) W=c 2/a:=hN 2
  refine ⟨x,hM ▸ one_ne_zero,?_⟩
  intro H
  change (W 2).re=0 at H
  simp only [E0,E1,E2,N0,N1,N2,H,mul_zero] at E
  apply haE
  unfold v
  apply (mul_right_cancel₀ h1)
  rw [div_mul_cancel₀ _ h1]
  linear_combination E
#print axioms actual_m_e_nonzero
end D5AtlasRawEGuard

