import D6SourceCoefficientExplicitAtlas
import D6SourceCoefficientSevenFixedOut
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6ActualIntegerAllInputs AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst AtlasD6PolyEmbed364 AtlasD6FourMap D6ActualAtlasJoin AtlasD6SevenActual
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def atlas75ExplicitFromG (G:Quad AtlasPI490)(hG:err G=0)(i:Fin 75):Fin 5→AtlasPI490:=
 if hi:i.val<60 then
   let j:Fin 60:=⟨i.val,hi⟩
   atlas75UnpermuteP (atlas75Ord j) (sgFixedOut (sgCoeffEval G.n G.h G.s G.z G.q tailCoeffAssign (sub_eq_zero.mp hG)) (atlas75Tag j) (atlas75Pos j))
 else atlas75LineP ⟨i.val-60,by omega⟩
theorem atlas75ExplicitFromG_valid (G:Quad AtlasPI490)(hG:err G=0)(i:Fin 75):cube (atlas75ExplicitFromG G hG i)=0:=by
 unfold atlas75ExplicitFromG
 split_ifs with hi
 · rw [atlas75UnpermuteP_cube]
   exact sgFixedOut_valid _ _ _
 · exact atlas75LineP_cube _
theorem atlas75ExplicitFromG_eval (G:Quad AtlasPI490)(hG:err G=0)(i:Fin 75)(v:Fin 490→ℤ)(hv:err (quadMap (MvPolynomial.eval v) G)=0):
 MvPolynomial.eval v∘atlas75ExplicitFromG G hG i=atlas75FullFromGamma i (quadMap (MvPolynomial.eval v) G) hv v:=by
 by_cases hi:i.val<60
 · unfold atlas75ExplicitFromG atlas75FullFromGamma
   rw [dif_pos hi,dif_pos hi]
   let j:Fin 60:=⟨i.val,hi⟩
   have he:=sgFixedSeven149_eval G.n G.h G.s G.z G.q tailCoeffAssign (sub_eq_zero.mp hG) (atlas75Tag j) (atlas75Pos j) v (sub_eq_zero.mp hv)
   have ht:MvPolynomial.eval v∘tailCoeffAssign=atlas75Tail v:=funext (tailCoeffAssign_eval v)
   rw [ht] at he
   funext k
   exact congrFun he (atlas75Order3 (atlas75Ord j) k)
 · unfold atlas75ExplicitFromG atlas75FullFromGamma
   rw [dif_neg hi,dif_neg hi]
   exact atlas75LineP_eval v _
theorem atlas75FullFromGamma_congr (i:Fin 75){g G:Quad ℤ}(e:g=G)(hg:err g=0)(hG:err G=0)(v:Fin 490→ℤ):
 atlas75FullFromGamma i g hg v=atlas75FullFromGamma i G hG v:=by subst G;rfl
attribute [local irreducible] atlasGammaExplicit490 atlasLiteral_v2
def atlas75FullExplicit {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75):Fin 5→AtlasPI490:=
 atlas75ExplicitFromG (atlasGammaExplicit490 x T L) (atlasGammaExplicit490_valid φ U I W hu hi hw hw' x T L basis) i
theorem atlas75FullExplicit_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75):cube (atlas75FullExplicit φ U I W hu hi hw hw' x T L basis i)=0:=atlas75ExplicitFromG_valid _ _ _
theorem atlas75FullExplicit_eval {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):MvPolynomial.eval v∘atlas75FullExplicit φ U I W hu hi hw hw' x T L basis i=atlas75FullActual φ U I W hu hi hw hw' x T L basis i v:=by
 unfold atlas75FullExplicit atlas75FullActual
 have hv:err (quadMap (MvPolynomial.eval v) (atlasGammaExplicit490 x T L))=0:=by
   rw [atlasGammaExplicit490_eval]
   exact atlasLiteral_v2_valid φ U I W hu hi hw hw' x T L basis (atlas75Gamma v)
 calc
   _=atlas75FullFromGamma i (quadMap (MvPolynomial.eval v) (atlasGammaExplicit490 x T L)) hv v:=atlas75ExplicitFromG_eval _ _ i v hv
   _=_:=atlas75FullFromGamma_congr _ (atlasGammaExplicit490_eval x T L v) _ _ _
#print axioms atlas75ExplicitFromG_valid
#print axioms atlas75ExplicitFromG_eval
#print axioms atlas75FullExplicit_valid
#print axioms atlas75FullExplicit_eval
end
end AtlasD6SourceMultiCRT
