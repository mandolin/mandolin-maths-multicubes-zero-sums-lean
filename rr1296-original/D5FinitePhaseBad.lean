import D5FiniteBad
namespace D5FinitePhaseBad
open QuadraticAlgebra D5SixNormBridge D5PhasePolynomial D5PhaseBaseChange
open D5ActualCommonScale D5OutsideIntegral D5OutsideTri D5RationalIntegral D5FiniteBad

theorem actual_finite_phase_bad (ps:List PrimePlace)(d A V:ℚ)(hV:V≠0)(w:Tri A)(eta:Q A):
    ∃ qs:List PrimePlace,qs.Nodup ∧ (∀ p,p∈ps→p∈qs) ∧
      ∀ p,p∉qs→
       (d:LF p)∈PadicInt.subring p.val ∧ (A:LF p)∈PadicInt.subring p.val ∧
       it (A:LF p) (Tmap (Rat.castHom (LF p)) A w) ∧
       iq (A:LF p) (Qmap (Rat.castHom (LF p)) A eta) ∧ Padic.valuation (V:LF p)=0:=by
  let as:List ℚ:=[d,A,V,V⁻¹,eta.re,eta.im]++List.ofFn (fun i:Fin 3=>(w i).re)++List.ofFn (fun i:Fin 3=>(w i).im)
  obtain ⟨qs,hn,hps,hout⟩:=finite_bad_enlargement ps as
  refine ⟨qs,hn,hps,?_⟩
  intro p hp
  have HI:∀ a:ℚ,a∈as→(a:LF p)∈PadicInt.subring p.val:=fun a ha=>rational_integral_outside_den p a (hout p hp a ha)
  have hVi:((V:LF p)⁻¹)∈PadicInt.subring p.val:=by
    rw [←Rat.cast_inv]
    exact HI _ (by simp [as])
  have hV0:(V:LF p)∈PadicInt.subring p.val:=HI _ (by simp [as])
  have hv1:0≤Padic.valuation (V:LF p):=(Padic.norm_le_one_iff_val_nonneg _).1 hV0
  have hv2:0≤Padic.valuation ((V:LF p)⁻¹):=(Padic.norm_le_one_iff_val_nonneg _).1 hVi
  rw [Padic.valuation_inv] at hv2
  refine ⟨HI _ (by simp [as]),HI _ (by simp [as]),?_,?_,by omega⟩
  · intro i
    constructor
    · change (((w i).re:ℚ):LF p)∈PadicInt.subring p.val
      exact HI _ (by fin_cases i <;> simp [as])
    · change (((w i).im:ℚ):LF p)∈PadicInt.subring p.val
      exact HI _ (by fin_cases i <;> simp [as])
  · exact ⟨HI _ (by simp [as]),HI _ (by simp [as])⟩

#print axioms actual_finite_phase_bad
end D5FinitePhaseBad

