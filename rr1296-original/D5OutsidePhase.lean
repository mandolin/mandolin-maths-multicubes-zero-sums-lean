import D5OutsideTri
namespace D5OutsidePhase
open QuadraticAlgebra D5SixNormBridge D5PhasePolynomial D5PhaseVector D5NormDivisibility
open D5OutsideIntegral D5OutsideTri D5ActualCommonScale D5PhaseSync D5OuterPrecisionRecover
variable {p:ℕ}[Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "S" => PadicInt.subring p

theorem poly_integral (d A:K)(hd:d∈S)(hA:A∈S)(w:Tri A)(hw:it A w)(eta:Q A)(he:iq A eta)
    (x:Fin 6→K)(hx:∀ i,x i∈S):it A (wPoly d A w eta x) ∧ iq A (lambdaPoly d A eta x):=by
  have hI:=it_input A x hx
  constructor
  · unfold wPoly
    exact it_scale A hA _ (iq_star A _ he) _ (it_mul d A hd hA _ _
      (it_mul d A hd hA _ _ hw hI) (it_adj d A hd hA _ (it_star A _ hI)))
  · unfold lambdaPoly
    exact iq_star A _ (iq_mul A hA _ _ he (it_norm d A hd hA _ hI))

theorem phaseVec_integral (d A:K)(hd:d∈S)(hA:A∈S)(w:Tri A)(hw:it A w)(eta:Q A)(he:iq A eta)
    (x:Fin 6→K)(hx:∀ i,x i∈S):∀ i,phaseVec d A w eta x i∈S:=by
  obtain ⟨H,L⟩:=poly_integral d A hd hA w hw eta he x hx
  intro i
  fin_cases i
  · exact (H 0).1
  · exact (H 1).1
  · exact (H 2).1
  · exact (H 0).2
  · exact (H 1).2
  · exact (H 2).2
  · exact L.1
  · exact L.2

theorem inverse_unit_mem (r:K)(hr:r≠0)(hv:Padic.valuation r=0):r⁻¹∈S:=by
  change ‖r⁻¹‖≤1
  rw [norm_inv,Padic.norm_eq_zpow_neg_valuation hr,hv,neg_zero,zpow_zero,inv_one]

/-- Actual eight decoded coordinates are integral away from the denominator
    primes and where R,V are local units. No additional numerator
    cancellation hypothesis is needed. -/
theorem local_decode_integral (p:PrimePlace)(d A R V:ℚ)(w:Tri A)(eta:Q A)(x:Fin 6→ℤ)
    (hd:(d:LF p)∈PadicInt.subring p.val)(hA:(A:LF p)∈PadicInt.subring p.val)
    (hw:it (A:LF p) (D5PhaseBaseChange.Tmap (Rat.castHom (LF p)) A w))
    (he:iq (A:LF p) (D5PhaseBaseChange.Qmap (Rat.castHom (LF p)) A eta))
    (hR:R≠0)(hV:V≠0)(vR:Padic.valuation (R:LF p)=0)(vV:Padic.valuation (V:LF p)=0):
    ∀ i,decode p V (fun j=>((globalVec d A R w eta x j:ℚ):LF p)) i∈PadicInt.subring p.val:=by
  rw [←scaled_base_change]
  have HX:∀ i:Fin 6,(((x i:ℤ_[p.val]):LF p))∈PadicInt.subring p.val:=fun i=>(x i:ℤ_[p.val]).property
  have H:=phaseVec_integral (d:LF p) (A:LF p) hd hA _ hw _ he _ HX
  have hRi:((R:LF p)⁻¹)∈PadicInt.subring p.val:=inverse_unit_mem _ (by exact_mod_cast hR) vR
  have hVi:((V:LF p)⁻¹)∈PadicInt.subring p.val:=inverse_unit_mem _ (by exact_mod_cast hV) vV
  have hS:∀ i,localScaled p d A R w eta (fun j=>(x j:ℤ_[p.val])) i∈PadicInt.subring p.val:=by
    intro i
    unfold localScaled localVec
    rw [div_eq_mul_inv]
    exact (PadicInt.subring p.val).mul_mem (H i) hRi
  intro i
  unfold decode
  split
  · rw [div_eq_mul_inv]
    exact (PadicInt.subring p.val).mul_mem (hS i) hVi
  · exact hS i

#print axioms poly_integral
#print axioms phaseVec_integral
#print axioms local_decode_integral
end D5OutsidePhase

