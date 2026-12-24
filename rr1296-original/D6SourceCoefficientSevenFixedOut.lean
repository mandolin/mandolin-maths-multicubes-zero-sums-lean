import D6SourceCoefficientFixedDivisor
set_option linter.all false
namespace AtlasD6SevenActual
open AtlasD6SevenInterface AtlasD6SourceMultiCRT AtlasD6CoefficientActual MvPolynomial
noncomputable local instance sgFixedOutCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
noncomputable section
theorem sgCoeffK_eq (F:SevenGammaR→+*AtlasPI490):F sgK=MvPolynomial.C sevenK:=by
 have h:=congrArg (MvPolynomial.C:ℤ→+*AtlasPI490) sgDen_literal
 simp only [map_mul,map_pow,map_ofNat] at h
 simpa only [sgK,map_mul,map_pow,map_ofNat] using h
theorem sgCoeffK_ne_zero:(MvPolynomial.C sevenK:AtlasPI490)≠0:=by
 intro h
 have hh:=MvPolynomial.C_injective (Fin 490) ℤ (h.trans (map_zero MvPolynomial.C).symm)
 exact (show sevenK≠0 by norm_num [sevenK]) hh
theorem sgCoeffWeighted_dvd (F:SevenGammaR→+*AtlasPI490)(tag:Fin 16)(pos:Bool)(j:Fin 5):
 MvPolynomial.C sevenK∣F (weighted sgBez (sgLocalCutQ tag pos) j):=by
 obtain ⟨a,ha⟩:=sgActualWeighted_fixedK tag pos j
 exact ⟨F a,by rw [ha,map_mul,sgCoeffK_eq]⟩
def sgFixedOut (F:SevenGammaR→+*AtlasPI490)(tag:Fin 16)(pos:Bool):Fin 5→AtlasPI490:=
 fun j=>F sgScale*fixedCoeffQuot sevenK (F (weighted sgBez (sgLocalCutQ tag pos) j))
theorem sgFixedOut_exact (F:SevenGammaR→+*AtlasPI490)(tag:Fin 16)(pos:Bool)(j:Fin 5):
 MvPolynomial.C sevenK*sgFixedOut F tag pos j=F sgScale*F (weighted sgBez (sgLocalCutQ tag pos) j):=by
 unfold sgFixedOut
 rw [mul_left_comm,fixedCoeffQuot_exact _ _ (sgCoeffWeighted_dvd F tag pos j)]
theorem sgFixedOut_valid (F:SevenGammaR→+*AtlasPI490)(tag:Fin 16)(pos:Bool):cube (sgFixedOut F tag pos)=0:=by
 obtain ⟨a,ha,hk⟩:=sgActualFinal_exists tag pos
 have ho:sgFixedOut F tag pos=F∘a:=by
   funext j
   apply mul_left_cancel₀ sgCoeffK_ne_zero
   rw [sgFixedOut_exact]
   have h:=congrArg F (hk j)
   simpa only [map_mul,sgCoeffK_eq,Function.comp_apply] using h.symm
 rw [ho]
 have h:=congrArg F ha
 simpa only [cube,map_sum,map_pow,map_zero,Function.comp_apply] using h
theorem sgFixedOut_eval (F:SevenGammaR→+*AtlasPI490)(tag:Fin 16)(pos:Bool)(v:Fin 490→ℤ):
 MvPolynomial.eval v∘sgFixedOut F tag pos=sgActualIntOut ((MvPolynomial.eval v).comp F) tag pos:=by
 funext j
 unfold sgFixedOut sgActualIntOut
 change MvPolynomial.eval v (F sgScale*fixedCoeffQuot sevenK (F (weighted sgBez (sgLocalCutQ tag pos) j)))=_
 rw [map_mul,fixedCoeffQuot_eval_exact _ _ (sgCoeffWeighted_dvd F tag pos j) (show sevenK≠0 by norm_num [sevenK])]
 rfl
theorem sgFixedSeven149_valid (n H S Z Q:AtlasPI490)(tail:Fin 149→AtlasPI490)(hq:4*Z^3-S^6+H^6=n*Q)(tag:Fin 16)(pos:Bool):
 cube (sgFixedOut (sgCoeffEval n H S Z Q tail hq) tag pos)=0:=sgFixedOut_valid _ _ _
theorem sgFixedSeven149_eval (n H S Z Q:AtlasPI490)(tail:Fin 149→AtlasPI490)(hq:4*Z^3-S^6+H^6=n*Q)(tag:Fin 16)(pos:Bool)
 (v:Fin 490→ℤ)(hv:4*(MvPolynomial.eval v Z)^3-(MvPolynomial.eval v S)^6+(MvPolynomial.eval v H)^6=MvPolynomial.eval v n*MvPolynomial.eval v Q):
 MvPolynomial.eval v∘sgFixedOut (sgCoeffEval n H S Z Q tail hq) tag pos=
 sgActualSeven149 (MvPolynomial.eval v n) (MvPolynomial.eval v H) (MvPolynomial.eval v S) (MvPolynomial.eval v Z) (MvPolynomial.eval v Q) (MvPolynomial.eval v∘tail) hv tag pos:=by
 rw [sgFixedOut_eval,sgCoeffEval_comp n H S Z Q tail hq v hv]
 rfl
#print axioms sgFixedOut_exact
#print axioms sgFixedOut_valid
#print axioms sgFixedSeven149_eval
end
end AtlasD6SevenActual

