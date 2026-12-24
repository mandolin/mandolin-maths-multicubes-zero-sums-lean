import D6SourceCoefficientPhysicalPowerBanks
set_option linter.all false
namespace D6RationalStartupAST
open AtlasD6GenericStart AtlasSixBridge D6ActualJbase D6Tag1DnormActual
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum AtlasD6ActualSpectrumPair AtlasCofSpectral
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
structure LowerTapes (B:Type*)[CommRing B][Nontrivial B] where
 u:Fin 16→Fin 6→B
 ut:Fin 16→Fin 6→B
 w0:Fin 16→WorkSix B
 w1:Fin 4→Fin 16→WorkSix B
 w2:Fin 4→Fin 16→WorkSix B
 w3:Fin 4→Fin 16→WorkSix B
 s1:Fin 4→Fin 16→WorkSix B
 s2:Fin 4→Fin 16→WorkSix B
def originalLowerTapes (f:P→+*B):LowerTapes B:=
 ⟨uAST f,utAST f,tapeW0AST f,tapeW1AST f,tapeW2AST f,tapeW3AST f,tapeS1AST f,tapeS2AST f⟩
def lowerTapesFromBanks (f:P→+*B)(e:Vector (B×B) 82)(c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82)(mom:Fin 4→Nat→B):LowerTapes B:=
 let w0:=extraFromBanks e mom (shAt 0 0)
 let w1:=fun j:Fin 4=>extraFromBanks e mom (shAt j 1)
 let w2:=fun j:Fin 4=>extraFromBanks e mom (shAt j 2)
 let w3:=fun j:Fin 4=>extraFromBanks e mom (shAt j 3)
 let S1:=fun j:Fin 4=>fun i:Fin 80=>AtlasD6Aux.sremReg (w1 j) (w1 j) w0 (w2 j) (bankE e) i.val
 let S2:=fun j:Fin 4=>fun i:Fin 80=>AtlasD6Aux.sremReg (w1 j) (w2 j) w0 (w3 j) (bankE e) i.val
 ⟨uFromBanks c p e,utFromBanks c p e,tapeFromPowerBanks c p 80 (by decide) w0,
  fun j=>tapeFromPowerBanks c p 80 (by decide) (w1 j),
  fun j=>tapeFromPowerBanks c p 80 (by decide) (w2 j),
  fun j=>tapeFromPowerBanks c p 80 (by decide) (w3 j),
  fun j=>tapeFromPowerBanks c p 79 (by decide) (S1 j),
  fun j=>tapeFromPowerBanks c p 79 (by decide) (S2 j)⟩
def fastLowerTapes (f:P→+*B):LowerTapes B:=
 let e:=fastOutputs f
 let c:=fastScalarPower f e
 let p:=fastPower f
 let m:=fun j=>momentBankFn (rAST f) (fAST f j)
 lowerTapesFromBanks f e c p m
attribute [local irreducible] fastOutputs fastScalarPower fastPower extraFromBanks tapeFromPowerBanks uAST utAST weightedAST extraAST bankE uFromBanks utFromBanks
theorem fastLowerTapes_eq (f:P→+*B):fastLowerTapes f=originalLowerTapes f:=by
 have hm (sh:Fin 4→Nat):extraFromBanks (fastOutputs f) (fun j=>momentBankFn (rAST f) (fAST f j)) sh=extraAST f sh:=by
   funext n
   unfold fastOutputs
   exact extraFromBanks_eq f sh n
 unfold fastLowerTapes lowerTapesFromBanks originalLowerTapes
 dsimp only
 simp only [hm,uFromBanks_eq,utFromBanks_eq,tapeFromPowerBanks_eq,bankE_eq]
 rfl
#print axioms fastLowerTapes_eq
end
end D6RationalStartupAST


