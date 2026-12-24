import D6SourceMultiLowerBankRelabel
import D6SourceGeneralLabelLowerPhase
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceRootRelabel AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6WeightedUpper
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualCRT GammaActualAllFixedNat
noncomputable section
variable {K:Type*}[Field K][CharZero K]
theorem generalLowerMonic (φ:ℚ→+*K)(v:Fin 364→ℤ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(negate:Bool):
 let d:=ldActual x T L v
 let D:=labelLateD (labelStartQ v) x T L d negate
 (crtTapePoly φ d D).Monic ∧ (crtTapePoly φ d D).natDegree=9:=by
 dsimp only
 unfold labelLateD lateDD crtTapePoly
 exact monic9Tape_spec φ (ldActual x T L v) _
theorem multiGeneralLowerRead (φ:ℚ→+*K){m:Nat}(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (v:Fin m→Fin 364→ℤ)(u:Fin m→ℚ)(negate:Bool)
 (U Ii W:K)(hu:U^3=2)(hi:Ii^2= -1)(hw:W^3=1)(hw':W≠1)
 (hd:∀ i j,φ (ldActual (x i) (T i) (L i) (v i) j)≠0)
 (hq:∀i,φ (q (v i))≠0)
 (old:∀i,LabelOld (x i) (T i) (L i) (v i) φ U Ii W):
 let d:=fun i=>ldActual (x i) (T i) (L i) (v i)
 let s:=fun i=>labelStartQ (v i)
 let B:=multiBank d u
 let D:=fun i=>portRelabel (localBankIn i)∘labelLateD (s i) (x i) (T i) (L i) (d i) negate
 let Y:=fun i=>portRelabel (localBankIn i)∘labelLateY (s i) (x i) (T i) (L i) (d i) negate
 let E:=fun i=>portRelabel (localBankIn i)∘labelLateE (s i) (x i) (T i) (L i) (d i) negate
 (∀i,(crtTapePoly φ B (D i)).Monic) ∧ (∀i,(crtTapePoly φ B (D i)).natDegree=9) ∧
 (∀i,((crtTapePoly φ B (Y i))^3-GammaActualUpperPE.Pe (intPhase negate:K))%ₘcrtTapePoly φ B (D i)=C (φ (q (v i)))*crtTapePoly φ B (E i)):=by
 dsimp only
 constructor
 · intro i
   rw [multiBankPoly_read]
   exact (generalLowerMonic φ (v i) (x i) (T i) (L i) negate).1
 constructor
 · intro i
   rw [multiBankPoly_read]
   exact (generalLowerMonic φ (v i) (x i) (T i) (L i) negate).2
 · intro i
   rw [multiBankPoly_read,multiBankPoly_read,multiBankPoly_read]
   exact labelActualLower_phase (x i) (T i) (L i) (v i) φ (hd i) U Ii W hu hi hw hw' (hq i) (old i) negate
#print axioms multiGeneralLowerRead
end
end AtlasD6SourceMultiCRT
