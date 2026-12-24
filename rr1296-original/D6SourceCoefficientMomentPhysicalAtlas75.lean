import D6SourceCoefficientMomentV3ActualRecurrence
set_option linter.all false
namespace D6RationalStartupAST
open AtlasD6GenericStart AtlasSixBridge D6ActualJbase D6Tag1DnormActual
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum AtlasD6ActualSpectrumPair AtlasCofSpectral
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
local instance : DecidableEq B:=Classical.decEq B
def lowerTapesSharedMom (f:P→+*B)(e:Vector (B×B) 82)(c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82)(mom:Fin 4→Nat→B):LowerTapes B:=
 let W:=sharedW e mom
 let w0:=W.w0
 let w1:=W.w1
 let w2:=W.w2
 let w3:=freezeFn (fun j=>freezeFn (v3FromW f W j))
 let tab:=sremCache (bankE e) (sremEightKeys w0 w1 w2 w3)
 let S1:=freezeFn (fun j:Fin 4=>readSremCache (bankE e) tab ⟨w1 j,w1 j,w0,w2 j⟩)
 let S2:=freezeFn (fun j:Fin 4=>readSremCache (bankE e) tab ⟨w1 j,w2 j,w0,w3 j⟩)
 ⟨freezeFn (uFromBanks c p e),freezeFn (utFromBanks c p e),freezeFn (tapeFromPowerBanks c p 80 (by decide) w0),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w1 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w2 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w3 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 79 (by decide) (S1 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 79 (by decide) (S2 j)))⟩




attribute [local irreducible] extraFromBanks tapeFromPowerBanks uFromBanks utFromBanks bankE adaptiveSremBank80 readSremCache
theorem lowerTapesSharedMom_eq (f:P→+*B)(e:Vector (B×B) 82)(c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82):
 lowerTapesSharedMom f e c p (fun j=>momentBankFn (rAST f) (fAST f j))=
 lowerTapesMemo f e c p (fun j=>momentBankFn (rAST f) (fAST f j)):=by
 have h1:(sharedW e (fun j=>momentBankFn (rAST f) (fAST f j))).w1=
   fun j=>extraFromBanks e (fun t=>momentBankFn (rAST f) (fAST f t)) (shAt j 1):=by
   funext j
   exact sharedW1_eq _ _ _
 have h2:(sharedW e (fun j=>momentBankFn (rAST f) (fAST f j))).w2=
   fun j=>extraFromBanks e (fun t=>momentBankFn (rAST f) (fAST f t)) (shAt j 2):=by
   funext j
   exact sharedW2_eq _ _ _
 unfold lowerTapesSharedMom lowerTapesMemo
 dsimp only
 simp only [freezeFn_eq,v3FromSharedW_eq,sharedW0_eq _ _ 0,h1,h2]
def fastLowerStateSharedMom (f:P→+*B):LowerState B:=
 let banks:=sharedFactorBanks f
 let e:=spectralFromFactorBanks f banks
 let z:=AtlasSix.mkZ (aAST f) (tauAST f) (e[1]).1
 let c:=fastC f e
 let tape:=lowerTapesSharedMom f e (fastScalarPower f e) (fastPower f) (momentFromFactorBanks f banks)
 lowerStateFromTapes f tape z c
attribute [local irreducible] fastOutputs fastPower lowerTapesSharedMom lowerTapesMemo lowerStateFromTapes
theorem fastLowerStateSharedMom_eq (f:P→+*B):fastLowerStateSharedMom f=fastLowerStateMemo f:=by
 unfold fastLowerStateSharedMom fastLowerStateMemo
 dsimp only
 rw [spectralFromFactorBanks_eq,momentFromFactorBanks_eq,freezeFn_eq,lowerTapesSharedMom_eq]
#print axioms lowerTapesSharedMom_eq
#print axioms fastLowerStateSharedMom_eq
end
end D6RationalStartupAST
namespace AtlasD6SourceMultiCRT
open D6RationalStartupAST AtlasD6ActualLowerSession AtlasD6UniversalStart D6ActualAtlasJoin AtlasD6Tag1Ungarded AtlasD6SourceCell AtlasD6SourceLabel AtlasD6SevenActual
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def sharedMomState:ScalarStateEval:=fastLowerStateSharedMom
theorem sharedMomState_eq (f:AtlasD6GenericStart.P→+*ℚ):sharedMomState f=fastLowerStateDP f:=
 (fastLowerStateSharedMom_eq f).trans (memoState_eq f)
theorem sharedMomPhysicalGamma_eq (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):
 physicalGammaViaState sharedMomState zero x T L v=actualGamma364_v2 zero x T L v:=
 physicalGammaViaState_eq sharedMomState sharedMomState_eq zero x T L v
theorem sharedMomAtlasLiteral_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):
 atlasLiteralViaState sharedMomState x T L v=atlasLiteral_v2 x T L v:=
 atlasLiteralViaState_eq sharedMomState sharedMomState_eq x T L v
theorem sharedMomAtlas75_eq {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):
 atlas75ViaState φ U I W hu hi hw hw' sharedMomState sharedMomState_eq x T L basis i v=atlas75FullActual φ U I W hu hi hw hw' x T L basis i v:=
 atlas75ViaState_eq φ U I W hu hi hw hw' sharedMomState sharedMomState_eq x T L basis i v
#print axioms sharedMomPhysicalGamma_eq
#print axioms sharedMomAtlasLiteral_eq
#print axioms sharedMomAtlas75_eq
end
end AtlasD6SourceMultiCRT
