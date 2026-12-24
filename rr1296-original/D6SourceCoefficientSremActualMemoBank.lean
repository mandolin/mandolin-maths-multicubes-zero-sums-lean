import D6SourceCoefficientSremMemoCache
import D6SourceCoefficientSremPhysicalViaState
set_option linter.all false
namespace D6RationalStartupAST
open AtlasD6GenericStart AtlasSixBridge D6ActualJbase D6Tag1DnormActual
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum AtlasD6ActualSpectrumPair AtlasCofSpectral
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
local instance : DecidableEq B:=Classical.decEq B
def lowerTapesMemo (f:P→+*B)(e:Vector (B×B) 82)(c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82)(mom:Fin 4→Nat→B):LowerTapes B:=
 let w0:=freezeFn (extraFromBanks e mom (shAt 0 0))
 let w1:=freezeFn (fun j:Fin 4=>freezeFn (extraFromBanks e mom (shAt j 1)))
 let w2:=freezeFn (fun j:Fin 4=>freezeFn (extraFromBanks e mom (shAt j 2)))
 let w3:=freezeFn (fun j:Fin 4=>freezeFn (extraFromBanks e mom (shAt j 3)))
 let tab:=sremCache (bankE e) (sremEightKeys w0 w1 w2 w3)
 let S1:=freezeFn (fun j:Fin 4=>readSremCache (bankE e) tab ⟨w1 j,w1 j,w0,w2 j⟩)
 let S2:=freezeFn (fun j:Fin 4=>readSremCache (bankE e) tab ⟨w1 j,w2 j,w0,w3 j⟩)
 ⟨freezeFn (uFromBanks c p e),freezeFn (utFromBanks c p e),freezeFn (tapeFromPowerBanks c p 80 (by decide) w0),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w1 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w2 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 80 (by decide) (w3 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 79 (by decide) (S1 j))),
  freezeFn (fun j=>freezeFn (tapeFromPowerBanks c p 79 (by decide) (S2 j)))⟩



attribute [local irreducible] freezeFn extraFromBanks tapeFromPowerBanks uFromBanks utFromBanks bankE adaptiveSremBank80 readSremCache
theorem lowerTapesMemo_eq (f:P→+*B)(e:Vector (B×B) 82)(c:Vector B 82)(p:Vector (Fin 16→Fin 6→B) 82)(mom:Fin 4→Nat→B):
 lowerTapesMemo f e c p mom=lowerTapesAdaptiveSparse f e c p mom:=by
 unfold lowerTapesMemo lowerTapesAdaptiveSparse
 dsimp only
 simp only [sremMemo1_eq,sremMemo2_eq]
def fastLowerStateMemo (f:P→+*B):LowerState B:=
 let e:=fastOutputs f
 let z:=AtlasSix.mkZ (aAST f) (tauAST f) (e[1]).1
 let c:=fastC f e
 let tape:=lowerTapesMemo f e (fastScalarPower f e) (fastPower f) (freezeFn (fun j=>momentBankFn (rAST f) (fAST f j)))
 lowerStateFromTapes f tape z c
attribute [local irreducible] fastOutputs fastPower lowerTapesMemo lowerTapesAdaptiveSparse lowerStateFromTapes
theorem fastLowerStateMemo_eq (f:P→+*B):fastLowerStateMemo f=fastLowerStateAdaptiveSparse f:=by
 unfold fastLowerStateMemo fastLowerStateAdaptiveSparse
 dsimp only
 rw [lowerTapesMemo_eq]
#print axioms lowerTapesMemo_eq
#print axioms fastLowerStateMemo_eq
end
end D6RationalStartupAST
namespace AtlasD6SourceMultiCRT
open D6RationalStartupAST AtlasD6ActualLowerSession AtlasD6UniversalStart D6ActualAtlasJoin AtlasD6Tag1Ungarded AtlasD6SourceCell AtlasD6SourceLabel AtlasD6SevenActual
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def memoState:ScalarStateEval:=fastLowerStateMemo
theorem memoState_eq (f:AtlasD6GenericStart.P→+*ℚ):memoState f=fastLowerStateDP f:=
 (fastLowerStateMemo_eq f).trans (fastLowerStateAdaptiveSparse_eq f)
theorem memoPhysicalGamma_eq (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):
 physicalGammaViaState memoState zero x T L v=actualGamma364_v2 zero x T L v:=
 physicalGammaViaState_eq memoState memoState_eq zero x T L v
theorem memoAtlasLiteral_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):
 atlasLiteralViaState memoState x T L v=atlasLiteral_v2 x T L v:=
 atlasLiteralViaState_eq memoState memoState_eq x T L v
theorem memoAtlas75_eq {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):
 atlas75ViaState φ U I W hu hi hw hw' memoState memoState_eq x T L basis i v=atlas75FullActual φ U I W hu hi hw hw' x T L basis i v:=
 atlas75ViaState_eq φ U I W hu hi hw hw' memoState memoState_eq x T L basis i v
theorem reciprocalAtlas75_eq {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):
 atlas75ViaState φ U I W hu hi hw hw' reciprocalState reciprocalState_eq x T L basis i v=atlas75FullActual φ U I W hu hi hw hw' x T L basis i v:=
 atlas75ViaState_eq φ U I W hu hi hw hw' reciprocalState reciprocalState_eq x T L basis i v
#print axioms memoAtlas75_eq
#print axioms reciprocalAtlas75_eq
#print axioms memoPhysicalGamma_eq
#print axioms memoAtlasLiteral_eq
end
end AtlasD6SourceMultiCRT

