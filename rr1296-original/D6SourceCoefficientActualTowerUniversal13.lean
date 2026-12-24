import D6SourceCoefficientUniversal13Explicit
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor AtlasSixBridge AtlasD6RingMap D6Tag1DnormActual AtlasD6StartMap D6ActualJbase
noncomputable section
def iUFromUniversal13:TapePI:=evIntPI iEArrayExplicit iC iPowers
def iUtFromUniversal13:TapePI:=evIntPI iEpArrayExplicit iC iPowers
theorem iUFromUniversal13_eq:iUFromUniversal13=iU:=by
 unfold iUFromUniversal13 iU
 rw [funext iEArrayExplicit_eq]
theorem iUtFromUniversal13_eq:iUtFromUniversal13=iUt:=by
 unfold iUtFromUniversal13 iUt
 rw [funext iEpArrayExplicit_eq]
def iDevUtFromUniversal13:Fin 6→LocalPI:=fun i=>∑ j:Fin 16,iAct j*iUtFromUniversal13 j i
def iHFromUniversal13:Fin 6→LocalPI:=iC^80 • (iJ+iVar 136 • iBar)+newMul iBar iDevUtFromUniversal13
theorem iDevUtFromUniversal13_eq:iDevUtFromUniversal13=iDevUt:=by
 unfold iDevUtFromUniversal13 iDevUt
 rw [iUtFromUniversal13_eq]
theorem iHFromUniversal13_eq:iHFromUniversal13=iH:=by
 unfold iHFromUniversal13 iH
 rw [iDevUtFromUniversal13_eq]
theorem actualNO_fromUniversal13:
 Prod.map (workMap liftP) (workMap liftP) pNO=
 centerNO tCenterP dCenterP nCenterP (intEncP iBar) 4 (fun k=>intEncP (iUFromUniversal13 k)) (intEncP iHFromUniversal13):=by
 rw [iUFromUniversal13_eq,iHFromUniversal13_eq]
 exact actualNO_coeff_center
#print axioms iUFromUniversal13_eq
#print axioms iHFromUniversal13_eq
#print axioms actualNO_fromUniversal13
end
end AtlasD6CoefficientActual
