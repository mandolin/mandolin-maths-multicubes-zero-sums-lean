import D6SourceCoefficientSremReciprocalExact
import D6SourceCoefficientPhysicalFastAtlas75DP
set_option linter.all false
namespace D6RationalStartupAST
open AtlasD6GenericStart AtlasSixBridge D6ActualJbase D6Tag1DnormActual
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum AtlasD6ActualSpectrumPair AtlasCofSpectral
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
local instance : DecidableEq B:=Classical.decEq B
theorem bankE_zero (f:P→+*B):bankE (fastOutputs f) 0=1:=by
 rw [bankE_eq]
 simp [eAST,pairAST,AtlasPolynomialLift.newt]
def lowerTapesFromSharedReciprocal (f:P→+*B)(e:Vector (B×B) 82)(c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82)(mom:Fin 4→Nat→B):LowerTapes B:=
 let w0:=freezeFn (extraFromBanks e mom (shAt 0 0))
 let w1:=freezeFn (fun j:Fin 4=>freezeFn (extraFromBanks e mom (shAt j 1)))
 let w2:=freezeFn (fun j:Fin 4=>freezeFn (extraFromBanks e mom (shAt j 2)))
 let w3:=freezeFn (fun j:Fin 4=>freezeFn (extraFromBanks e mom (shAt j 3)))
 let H:=D6SharedReciprocal.inverse (Polynomial.ofFn 82 (bankE e)) 7
 let S1:=freezeFn (fun j:Fin 4=>D6SharedReciprocal.sremWithInverse (w1 j) (w1 j) w0 (w2 j) H)
 let S2:=freezeFn (fun j:Fin 4=>D6SharedReciprocal.sremWithInverse (w1 j) (w2 j) w0 (w3 j) H)
 ⟨freezeFn (uFromBanks c p e),freezeFn (utFromBanks c p e),freezeFn (tapeFromPowerBanks c p 80 (by decide) w0),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w1 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w2 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w3 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 79 (by decide) (S1 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 79 (by decide) (S2 j)))⟩


attribute [local irreducible] freezeFn extraFromBanks tapeFromPowerBanks uFromBanks utFromBanks bankE D6SharedReciprocal.sremWithInverse
theorem lowerTapesFromSharedReciprocal_eq (f:P→+*B)(e:Vector (B×B) 82)(c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82)(mom:Fin 4→Nat→B)(h0:bankE e 0=1):
 lowerTapesFromSharedReciprocal f e c p mom=lowerTapesFromBanksDP f e c p mom:=by
 unfold lowerTapesFromSharedReciprocal lowerTapesFromBanksDP
 dsimp only
 simp only [D6SharedReciprocal.sremWithInverse_eq _ _ _ _ _ h0]
def fastLowerStateReciprocal (f:P→+*B):LowerState B:=
 let e:=fastOutputs f
 let z:=AtlasSix.mkZ (aAST f) (tauAST f) (e[1]).1
 let c:=fastC f e
 let tape:=lowerTapesFromSharedReciprocal f e (fastScalarPower f e) (fastPower f) (freezeFn (fun j=>momentBankFn (rAST f) (fAST f j)))
 lowerStateFromTapes f tape z c
attribute [local irreducible] fastOutputs fastPower lowerTapesFromSharedReciprocal lowerTapesFromBanksDP lowerStateFromTapes
theorem fastLowerStateReciprocal_eq (f:P→+*B):fastLowerStateReciprocal f=fastLowerStateDP f:=by
 unfold fastLowerStateReciprocal fastLowerStateDP
 dsimp only
 rw [lowerTapesFromSharedReciprocal_eq _ _ _ _ _ (bankE_zero f)]
#print axioms bankE_zero
#print axioms lowerTapesFromSharedReciprocal_eq
#print axioms fastLowerStateReciprocal_eq
end
end D6RationalStartupAST
