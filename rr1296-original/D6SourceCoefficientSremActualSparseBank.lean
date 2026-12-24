import D6SourceCoefficientSremSparseAdaptive
import D6SourceCoefficientSremActualSharedBank
set_option linter.all false
namespace D6RationalStartupAST
open AtlasD6GenericStart AtlasSixBridge D6ActualJbase D6Tag1DnormActual
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum AtlasD6ActualSpectrumPair AtlasCofSpectral
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
local instance : DecidableEq B:=Classical.decEq B
def lowerTapesAdaptiveSparse (f:P→+*B)(e:Vector (B×B) 82)(c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82)(mom:Fin 4→Nat→B):LowerTapes B:=
 let w0:=freezeFn (extraFromBanks e mom (shAt 0 0))
 let w1:=freezeFn (fun j:Fin 4=>freezeFn (extraFromBanks e mom (shAt j 1)))
 let w2:=freezeFn (fun j:Fin 4=>freezeFn (extraFromBanks e mom (shAt j 2)))
 let w3:=freezeFn (fun j:Fin 4=>freezeFn (extraFromBanks e mom (shAt j 3)))
 let S1:=freezeFn (fun j:Fin 4=>adaptiveSremBank80 (w1 j) (w1 j) w0 (w2 j) (bankE e))
 let S2:=freezeFn (fun j:Fin 4=>adaptiveSremBank80 (w1 j) (w2 j) w0 (w3 j) (bankE e))
 ⟨freezeFn (uFromBanks c p e),freezeFn (utFromBanks c p e),freezeFn (tapeFromPowerBanks c p 80 (by decide) w0),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w1 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w2 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w3 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 79 (by decide) (S1 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 79 (by decide) (S2 j)))⟩


attribute [local irreducible] freezeFn extraFromBanks tapeFromPowerBanks uFromBanks utFromBanks bankE adaptiveSremBank80
theorem lowerTapesAdaptiveSparse_eq (f:P→+*B)(e:Vector (B×B) 82)(c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82)(mom:Fin 4→Nat→B):
 lowerTapesAdaptiveSparse f e c p mom=lowerTapesFromBanksDP f e c p mom:=by
 unfold lowerTapesAdaptiveSparse lowerTapesFromBanksDP
 dsimp only
 simp only [adaptiveSremBank80_eq]
def fastLowerStateAdaptiveSparse (f:P→+*B):LowerState B:=
 let e:=fastOutputs f
 let z:=AtlasSix.mkZ (aAST f) (tauAST f) (e[1]).1
 let c:=fastC f e
 let tape:=lowerTapesAdaptiveSparse f e (fastScalarPower f e) (fastPower f) (freezeFn (fun j=>momentBankFn (rAST f) (fAST f j)))
 lowerStateFromTapes f tape z c
attribute [local irreducible] fastOutputs fastPower lowerTapesAdaptiveSparse lowerTapesFromBanksDP lowerStateFromTapes
theorem fastLowerStateAdaptiveSparse_eq (f:P→+*B):fastLowerStateAdaptiveSparse f=fastLowerStateDP f:=by
 unfold fastLowerStateAdaptiveSparse fastLowerStateDP
 dsimp only
 rw [lowerTapesAdaptiveSparse_eq]
#print axioms lowerTapesAdaptiveSparse_eq
#print axioms fastLowerStateAdaptiveSparse_eq
end
end D6RationalStartupAST
