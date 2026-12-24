import D6SourceCoefficientPhysicalSremBank
set_option linter.all false
namespace D6RationalStartupAST
open AtlasD6GenericStart AtlasSixBridge D6ActualJbase D6Tag1DnormActual
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum AtlasD6ActualSpectrumPair AtlasCofSpectral
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def freezeFn {A:Type*}{n:Nat}(f:Fin n→A):Fin n→A:=
 let v:=Vector.ofFn f
 fun i=>v[i.val]'i.isLt
theorem freezeFn_eq {A:Type*}{n:Nat}(f:Fin n→A):freezeFn f=f:=by
 funext i; simp [freezeFn]
def lowerTapesFromBanksDP (f:P→+*B)(e:Vector (B×B) 82)(c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82)(mom:Fin 4→Nat→B):LowerTapes B:=
 let w0:=freezeFn (extraFromBanks e mom (shAt 0 0))
 let w1:=freezeFn (fun j:Fin 4=>freezeFn (extraFromBanks e mom (shAt j 1)))
 let w2:=freezeFn (fun j:Fin 4=>freezeFn (extraFromBanks e mom (shAt j 2)))
 let w3:=freezeFn (fun j:Fin 4=>freezeFn (extraFromBanks e mom (shAt j 3)))
 let S1:=freezeFn (fun j:Fin 4=>sremBank80 (w1 j) (w1 j) w0 (w2 j) (bankE e))
 let S2:=freezeFn (fun j:Fin 4=>sremBank80 (w1 j) (w2 j) w0 (w3 j) (bankE e))
 ⟨freezeFn (uFromBanks c p e),freezeFn (utFromBanks c p e),freezeFn (tapeFromPowerBanks c p 80 (by decide) w0),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w1 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w2 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w3 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 79 (by decide) (S1 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 79 (by decide) (S2 j)))⟩

attribute [local irreducible] extraFromBanks tapeFromPowerBanks uFromBanks utFromBanks bankE
theorem lowerTapesFromBanksDP_eq (f:P→+*B)(e:Vector (B×B) 82)(c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82)(mom:Fin 4→Nat→B):
 lowerTapesFromBanksDP f e c p mom=lowerTapesFromBanks f e c p mom:=by
 unfold lowerTapesFromBanksDP lowerTapesFromBanks
 dsimp only
 simp only [freezeFn_eq,sremBank80_eq]
#print axioms lowerTapesFromBanksDP_eq
end
end D6RationalStartupAST


