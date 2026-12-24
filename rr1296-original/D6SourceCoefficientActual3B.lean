import D6SourceCoefficientActualNu
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6PolyNu AtlasD6PolyJ AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor AtlasSixBridge AtlasD6RingMap D6Tag1DnormActual AtlasD6StartMap D6ActualJbase AtlasD6RelativeMap AtlasD6PolyCof AtlasD6PolyTape AtlasD6ActualStartupUnit
noncomputable section
theorem coeff_pUnit_mem (j:Fin 6):workMap liftP (pUnit j)∈intOrderP:=by
 let a:Fin 6→ℤ:=knew (fun i=>if i=j then 1 else 0)
 refine ⟨fun i=>MvPolynomial.C (a i),?_⟩
 apply work_grid_ext
 intro v
 rw [eval_intEncP,work_lift_eval,evalUnit]
 have h:MvPolynomial.eval v∘(fun i=>MvPolynomial.C (a i):Fin 6→LocalPI)=a:=by
   funext i;simp [Function.comp_def]
 rw [h]
 have hs:castVec a=knew (unitOld j):=by
   funext i
   fin_cases i <;> simp [castVec,a,knew,unitOld,Int.cast_sub,Int.cast_mul]
 unfold intEnc
 rw [hs,old_surj]
theorem centeredP_zero:CenteredP (0:Fin 16→WP364):=by
 refine ⟨0,fun _=>intOrderP.zero_mem,?_⟩
 funext i
 change 0=centerEmbed (rationalWP (1/2)) 4 (0:Fin 16→WP364) i
 rw [center_array16 rationalWP]
 simp
theorem coeff_liftZero:CenteredP (workMap liftP∘(0:Fin 16→AtlasD6PolyNu.WP)):=by
 rw [show workMap liftP∘(0:Fin 16→AtlasD6PolyNu.WP)=0 from funext (fun j=>map_zero (workMap liftP))]
 exact centeredP_zero
theorem coeff_liftSmul (c:AtlasD6PolyNu.WP)(hc:workMap liftP c∈intOrderP)(W:Fin 16→AtlasD6PolyNu.WP)(h:CenteredP (workMap liftP∘W)):
 CenteredP (workMap liftP∘(c•W)):=by
 rw [AtlasD6RelativeMap.smul_map]
 exact centeredP_smul _ hc _ h
theorem coeff_unitW0 (j:Fin 6):CenteredP (workMap liftP∘(pUnit j•tapeW0)):=coeff_liftSmul _ (coeff_pUnit_mem j) _ coeff_W0_center
theorem coeff_twoW0 :CenteredP (workMap liftP∘((2:AtlasD6PolyNu.WP)•tapeW0)):=by
 apply coeff_liftSmul _ _ _ coeff_W0_center
 rw [map_ofNat]
 exact natP_mem 2
theorem coeff_negW0 :CenteredP (workMap liftP∘((-1:AtlasD6PolyNu.WP)•tapeW0)):=by
 apply coeff_liftSmul _ _ _ coeff_W0_center
 rw [map_neg,map_one]
 exact intOrderP.neg_mem intOrderP.one_mem
theorem coeff_pB364:hasIntegralCoeffs pB364:=coeff_scaledNu _ coeff_W0_center
theorem coeff_pBU364:hasIntegralCoeffs pBU364:=coeff_scaledNu _ (coeff_unitW0 1)
theorem coeff_pBI364:hasIntegralCoeffs pBI364:=coeff_scaledNu _ (coeff_unitW0 3)
#print axioms coeff_pB364
#print axioms coeff_pBU364
#print axioms coeff_pBI364
end
end AtlasD6CoefficientActual
