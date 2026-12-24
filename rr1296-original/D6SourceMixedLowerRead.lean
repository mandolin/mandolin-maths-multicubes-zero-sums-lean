import D6SourceMixedLane
import D6SourceMultiGeneralLowerRead
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceRootRelabel AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6WeightedUpper
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualCRT GammaActualAllFixedNat
noncomputable section
variable {K:Type*}[Field K][CharZero K]
def mdActual (z:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):Fin 364→ℚ:=mixedBank (labelStartQ v) z x T L
theorem mixedLowerMonic (φ:ℚ→+*K)(v:Fin 364→ℤ)(z:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(negate:Bool):
 let d:=mdActual z x T L v
 let D:=mixedLateD (labelStartQ v) z x T L d negate
 (crtTapePoly φ d D).Monic ∧ (crtTapePoly φ d D).natDegree=9:=by
 cases z
 · exact generalLowerMonic φ v x T L negate
 · change (crtTapePoly φ (zdActual v) (zeroLateD (labelStartQ v) (zdActual v) negate)).Monic ∧ (crtTapePoly φ (zdActual v) (zeroLateD (labelStartQ v) (zdActual v) negate)).natDegree=9
   unfold zeroLateD lateDD crtTapePoly
   exact monic9Tape_spec φ (zdActual v) _
theorem mixedLowerRead (φ:ℚ→+*K){m:Nat}(z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (v:Fin m→Fin 364→ℤ)(u:Fin m→ℚ)(negate:Bool)
 (U Ii W:K)(hu:U^3=2)(hi:Ii^2= -1)(hw:W^3=1)(hw':W≠1)
 (hd:∀ i j,φ (mdActual (z i) (x i) (T i) (L i) (v i) j)≠0)
 (hq:∀i,φ (q (v i))≠0)
 (old:∀i,z i=false→LabelOld (x i) (T i) (L i) (v i) φ U Ii W):
 let d:=fun i=>mdActual (z i) (x i) (T i) (L i) (v i)
 let s:=fun i=>labelStartQ (v i)
 let B:=multiBank d u
 let D:=fun i=>portRelabel (localBankIn i)∘mixedLateD (s i) (z i) (x i) (T i) (L i) (d i) negate
 let Y:=fun i=>portRelabel (localBankIn i)∘mixedLateY (s i) (z i) (x i) (T i) (L i) (d i) negate
 let E:=fun i=>portRelabel (localBankIn i)∘mixedLateE (s i) (z i) (x i) (T i) (L i) (d i) negate
 (∀i,(crtTapePoly φ B (D i)).Monic) ∧ (∀i,(crtTapePoly φ B (D i)).natDegree=9) ∧
 (∀i,((crtTapePoly φ B (Y i))^3-GammaActualUpperPE.Pe (intPhase negate:K))%ₘcrtTapePoly φ B (D i)=C (φ (q (v i)))*crtTapePoly φ B (E i)):=by
 dsimp only
 constructor
 · intro i;rw [multiBankPoly_read];exact (mixedLowerMonic φ (v i) (z i) (x i) (T i) (L i) negate).1
 constructor
 · intro i;rw [multiBankPoly_read];exact (mixedLowerMonic φ (v i) (z i) (x i) (T i) (L i) negate).2
 · intro i
   rw [multiBankPoly_read,multiBankPoly_read,multiBankPoly_read]
   cases e:z i
   · have hi0:∀j,φ (ldActual (x i) (T i) (L i) (v i) j)≠0:=by simpa only [ldActual,mdActual,e,mixedBank,Bool.false_eq_true,if_false] using hd i
     simp only [mdActual,e,mixedBank,mixedLateD,mixedLateY,mixedLateE,Bool.false_eq_true,if_false]
     exact labelActualLower_phase (x i) (T i) (L i) (v i) φ hi0 U Ii W hu hi hw hw' (hq i) (old i e) negate
   · have hi0:∀j,φ (zdActual (v i) j)≠0:=by simpa only [zdActual,mdActual,e,mixedBank,if_true] using hd i
     simp only [mdActual,e,mixedBank,mixedLateD,mixedLateY,mixedLateE,if_true]
     exact zeroActualLower_phase (v i) φ hi0 negate
#print axioms mixedLowerMonic
#print axioms mixedLowerRead
end
end AtlasD6SourceMultiCRT
