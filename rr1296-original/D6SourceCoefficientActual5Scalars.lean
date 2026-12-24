import D6SourceCoefficientActualQ
import D6SourceCoefficientActual3B
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6PolyNu AtlasD6PolyJ AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor AtlasSixBridge AtlasD6RingMap D6Tag1DnormActual AtlasD6StartMap D6ActualJbase AtlasD6RelativeMap AtlasD6PolyCof AtlasD6PolyTape AtlasD6ActualStartupUnit
noncomputable section
theorem coeff_peI364:hasIntegralCoeffs peI364:=
 coeff_scaledQval _ _ _ _ _ (coeff_unitW0 3) (coeff_unitW0 3) coeff_W0_center coeff_negW0 coeff_liftZero
theorem coeff_peU364:hasIntegralCoeffs peU364:=by
 unfold peU364 peU
 let X:=pUnit 1•tapeW0
 let Y:=pUnit 2•tapeW0
 let Q1:=pQval X X tapeW0 Y 0
 let Q2:=pQval X Y tapeW0 ((2:AtlasD6PolyNu.WP)•tapeW0) 0
 have h1:=hasIntegral_mul (coeff_scaledNu X (coeff_unitW0 1))
   (coeff_scaledQval X X tapeW0 Y 0 (coeff_unitW0 1) (coeff_unitW0 1) coeff_W0_center (coeff_unitW0 2) coeff_liftZero)
 have h2:=hasIntegral_mul (coeff_scaledNu tapeW0 coeff_W0_center)
   (coeff_scaledQval X Y tapeW0 _ 0 (coeff_unitW0 1) (coeff_unitW0 2) coeff_W0_center coeff_twoW0 coeff_liftZero)
 have h:=hasIntegral_add h1 h2
 change hasIntegralCoeffs (liftP (4096*(pNu X*Q1+pNu tapeW0*Q2)))
 rw [show 4096*(pNu X*Q1+pNu tapeW0*Q2)=(16*pNu X)*(256*Q1)+(16*pNu tapeW0)*(256*Q2) by ring]
 simp only [map_add,map_mul] at h ⊢
 exact h
#print axioms coeff_peU364
#print axioms coeff_peI364
end
end AtlasD6CoefficientActual

