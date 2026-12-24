import D6SourceSevenGammaLocalExactCuts
import D6SourceSevenFinalForwardConditional
set_option linter.all false
namespace AtlasD6SevenActual
open AtlasD6SevenInterface
noncomputable local instance sgFinalActualCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
theorem sgActualFinal_exists (tag:Fin 16)(pos:Bool):
 ∃out:Fin 5→SevenGammaR, cube out=0 ∧
 ∀j,sgK*out j=sgScale*weighted sgBez (sgLocalCutQ tag pos) j:=
 sgFinalForward_exists tag pos (sgLocalCutQ tag pos) (sgLocalCutQ_exact tag pos)
theorem sgActualWeighted_fixedK (tag:Fin 16)(pos:Bool)(j:Fin 5):sgK∣weighted sgBez (sgLocalCutQ tag pos) j:=by
 classical
 have hd:∀s k,sgK∣sgLocalCutQ tag pos s k:=fun s k=>
   sgLocalFixedK s (sevenPowers s) _ _ (sgLocalCutQ_exact tag pos s k) (sgRaw5_fixedK tag pos k)
 unfold weighted
 apply Finset.dvd_sum
 intro i hi
 exact dvd_mul_of_dvd_right (hd i j) _
theorem sgDen_literal : ((2:ℤ)^152*3^40)=sevenK:=by norm_num [sevenK]
theorem sgEval_K (f:SevenGammaR→+*ℤ):f sgK=sevenK:=by
 simp only [sgK,map_mul,map_pow,map_ofNat,sgDen_literal]
noncomputable def sgActualIntOut (f:SevenGammaR→+*ℤ)(tag:Fin 16)(pos:Bool):Fin 5→ℤ:=
 fun j=>f sgScale*(f (weighted sgBez (sgLocalCutQ tag pos) j)/sevenK)
theorem sgActualInt_weighted_exact (f:SevenGammaR→+*ℤ)(tag:Fin 16)(pos:Bool)(j:Fin 5):
 sevenK∣f (weighted sgBez (sgLocalCutQ tag pos) j):=by
 obtain ⟨q,hq⟩:=sgActualWeighted_fixedK tag pos j
 exact ⟨f q,by rw [hq,map_mul,sgEval_K]⟩
theorem sgActualIntOut_exact (f:SevenGammaR→+*ℤ)(tag:Fin 16)(pos:Bool)(j:Fin 5):
 sevenK*sgActualIntOut f tag pos j=f sgScale*f (weighted sgBez (sgLocalCutQ tag pos) j):=by
 have h:=Int.ediv_mul_cancel (sgActualInt_weighted_exact f tag pos j)
 unfold sgActualIntOut
 calc
  _=f sgScale*((f (weighted sgBez (sgLocalCutQ tag pos) j)/sevenK)*sevenK):=by ring
  _=_:=by rw [h]
theorem sgActualIntOut_valid (f:SevenGammaR→+*ℤ)(tag:Fin 16)(pos:Bool):cube (sgActualIntOut f tag pos)=0:=by
 obtain ⟨out,hc,ho⟩:=sgActualFinal_exists tag pos
 have hne:sevenK≠0:=by norm_num [sevenK]
 have hEq:sgActualIntOut f tag pos=fun j=>f (out j):=by
   funext j
   apply mul_left_cancel₀ hne
   rw [sgActualIntOut_exact]
   have h:=congrArg f (ho j)
   simpa only [map_mul,sgEval_K] using h.symm
 rw [hEq]
 have h:=congrArg f hc
 simpa only [cube,map_sum,map_pow,map_zero] using h
#print axioms sgActualFinal_exists
#print axioms sgActualWeighted_fixedK
#print axioms sgActualInt_weighted_exact
#print axioms sgActualIntOut_exact
#print axioms sgActualIntOut_valid
end AtlasD6SevenActual
