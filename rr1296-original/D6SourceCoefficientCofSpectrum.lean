import D6SourceCoefficientStartupIntTower
import D6CleanPolyTape
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6PolyW AtlasD6PolyTape AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis AtlasMaskTensor
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
open D6ActualJbase AtlasD6Aux AtlasD6PolyNu AtlasD6StartMap AtlasD6RingMap AtlasSixBridge AtlasD6ActualSpectrumPair AtlasD6PhysicalProduction AtlasD6PhysicalRead AtlasD6PhysicalAux AtlasCofSpectral
noncomputable section
def iF (j:Fin 4):Fact LocalPI:=
 valFactor iR (factorK j) ⟨iEmbed (blockIdx j 0),iEmbed (blockIdx j 1),iEmbed (blockIdx j 2),iEmbed (blockIdx j 3),iEmbed (blockIdx j 4),iEmbed (blockIdx j 5),iEmbed (blockIdx j 6)⟩
theorem coeff_iF (j:Fin 4):mapFact localCoeffCast (iF j)=mapFact liftP (pF j):=by
 have h(i:Fin 137):liftP (AtlasD6GenericStart.vars i)=pEmbed i:=by simp [AtlasD6GenericStart.vars,liftP]
 unfold iF pF pBlock valFactor mapFact vBlock
 simp only [map_mul,map_pow,map_add,map_sub,map_ofNat,map_intCast,coeff_pR_exact,coeff_iEmbed,h]
theorem coeff_iEArray (j:Fin 82):localCoeffCast (iEArray j)=liftP (pE AtlasD6GenericStart.vars pR j):=Classical.choose_spec (coeff_pE j)
def iExtra (sh:Fin 4→Nat)(n:Fin 81):LocalPI:=
 ∑ i:Fin (n.val+1),((-1:LocalPI)^i.val*∏ j:Fin 4,momAt iR (iF j) (i.val+sh j))*iEArray ⟨n.val-i.val,by omega⟩
theorem coeff_iExtra (sh:Fin 4→Nat)(n:Fin 81):localCoeffCast (iExtra sh n)=liftP (pExtra sh n):=by
 unfold iExtra pExtra
 rw [map_sum,map_sum]
 apply Finset.sum_congr rfl
 intro i hi
 simp only [map_mul,map_pow,map_neg,map_one,map_prod,actual_momAt_map,coeff_iF,coeff_iEArray,coeff_pR_exact]
def iW0:Fin 81→LocalPI:=iExtra (shAt 0 0)
def iW1 (j:Fin 4):Fin 81→LocalPI:=iExtra (shAt j 1)
def iW2 (j:Fin 4):Fin 81→LocalPI:=iExtra (shAt j 2)
def iW3 (j:Fin 4):Fin 81→LocalPI:=iExtra (shAt j 3)
theorem coeff_iW0 (j:Fin 81):localCoeffCast (iW0 j)=liftP (pW0 j):=coeff_iExtra _ _
theorem coeff_iW1 (k:Fin 4)(j:Fin 81):localCoeffCast (iW1 k j)=liftP (pW1 k j):=coeff_iExtra _ _
theorem coeff_iW2 (k:Fin 4)(j:Fin 81):localCoeffCast (iW2 k j)=liftP (pW2 k j):=coeff_iExtra _ _
theorem coeff_iW3 (k:Fin 4)(j:Fin 81):localCoeffCast (iW3 k j)=liftP (pW3 k j):=coeff_iExtra _ _
def iS1 (j:Fin 4)(n:Fin 80):LocalPI:=sremReg (iW1 j) (iW1 j) iW0 (iW2 j) iEArray n.val
def iS2 (j:Fin 4)(n:Fin 80):LocalPI:=sremReg (iW1 j) (iW2 j) iW0 (iW3 j) iEArray n.val
theorem coeff_iS1 (j:Fin 4)(n:Fin 80):localCoeffCast (iS1 j n)=liftP (pS1 j n):=by
 unfold iS1 pS1
 rw [sremMap,sremMap,show localCoeffCast∘iW1 j=liftP∘pW1 j from funext (coeff_iW1 j),
   show localCoeffCast∘iW0=liftP∘pW0 from funext coeff_iW0,
   show localCoeffCast∘iW2 j=liftP∘pW2 j from funext (coeff_iW2 j),
   show localCoeffCast∘iEArray=liftP∘pE AtlasD6GenericStart.vars pR from funext coeff_iEArray]
theorem coeff_iS2 (j:Fin 4)(n:Fin 80):localCoeffCast (iS2 j n)=liftP (pS2 j n):=by
 unfold iS2 pS2
 rw [sremMap,sremMap,show localCoeffCast∘iW1 j=liftP∘pW1 j from funext (coeff_iW1 j),
   show localCoeffCast∘iW2 j=liftP∘pW2 j from funext (coeff_iW2 j),
   show localCoeffCast∘iW0=liftP∘pW0 from funext coeff_iW0,
   show localCoeffCast∘iW3 j=liftP∘pW3 j from funext (coeff_iW3 j),
   show localCoeffCast∘iEArray=liftP∘pE AtlasD6GenericStart.vars pR from funext coeff_iEArray]
#print axioms coeff_iExtra
#print axioms coeff_iS1
#print axioms coeff_iS2
end
end AtlasD6CoefficientActual


