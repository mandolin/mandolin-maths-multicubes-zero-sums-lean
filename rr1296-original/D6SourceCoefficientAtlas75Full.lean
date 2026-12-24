import D6SourceCoefficientSeven149Model
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6ActualIntegerAllInputs AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst AtlasD6PolyEmbed364 AtlasD6FourMap D6ActualAtlasJoin AtlasD6SevenActual
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def atlas75UnpermuteP (o:Fin 3)(x:Fin 5→AtlasPI490):Fin 5→AtlasPI490:=fun j=>x (atlas75Order3 o j)
def atlas75LineP (o:Fin 15):Fin 5→AtlasPI490:=fun j=>
 (![MvPolynomial.X 0,-MvPolynomial.X 0,MvPolynomial.X 1,-MvPolynomial.X 1,0]:Fin 5→AtlasPI490) (atlas75Order15 o j)
theorem atlas75UnpermuteP_cube (o:Fin 3)(x:Fin 5→AtlasPI490):cube (atlas75UnpermuteP o x)=cube x:=by
 fin_cases o <;> simp [cube,atlas75UnpermuteP,atlas75Order3,Fin.sum_univ_succ] <;> ring
theorem atlas75LineP_cube (o:Fin 15):cube (atlas75LineP o)=0:=by
 fin_cases o <;> simp [cube,atlas75LineP,atlas75Order15,Fin.sum_univ_succ] <;> ring
theorem atlas75LineP_eval (v:Fin 490→ℤ)(o:Fin 15):
 MvPolynomial.eval v∘atlas75LineP o=atlas75Line o (v 0) (v 1):=by
 funext j
 unfold atlas75LineP atlas75Line
 change MvPolynomial.eval v ((![MvPolynomial.X 0,-MvPolynomial.X 0,MvPolynomial.X 1,-MvPolynomial.X 1,0]:Fin 5→AtlasPI490) (atlas75Order15 o j))=_
 generalize atlas75Order15 o j=k
 fin_cases k <;> simp
theorem atlas75Stage_congr (i:Fin 60){g G:Quad ℤ}(h:g=G)(hg:err g=0)(hG:err G=0)(tail:Fin 149→ℤ):
 atlas75Stage i g hg tail=atlas75Stage i G hG tail:=by
 subst G;rfl
theorem atlas75Stage_coeff_model (i:Fin 60)(G:Quad AtlasPI490)(hG:err G=0):
 ∃P:Fin 5→AtlasPI490,cube P=0 ∧
 ∀v:Fin 490→ℤ,∀h:err (quadMap (MvPolynomial.eval v) G)=0,
 MvPolynomial.eval v∘P=atlas75Stage i (quadMap (MvPolynomial.eval v) G) h (atlas75Tail v):=by
 obtain ⟨P,hP,hEval⟩:=sgCoeffEval_out G.n G.h G.s G.z G.q tailCoeffAssign (sub_eq_zero.mp hG) (atlas75Tag i) (atlas75Pos i)
 refine ⟨atlas75UnpermuteP (atlas75Ord i) P,?_,?_⟩
 · rw [atlas75UnpermuteP_cube,hP]
 · intro v hv
   have he:=hEval v (sub_eq_zero.mp hv)
   have ht:MvPolynomial.eval v∘tailCoeffAssign=atlas75Tail v:=funext (tailCoeffAssign_eval v)
   rw [ht] at he
   funext j
   exact congrFun he (atlas75Order3 (atlas75Ord i) j)
theorem atlas75FullActual_coeff_model {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75):
 ∃P:Fin 5→AtlasPI490,cube P=0 ∧ ∀v:Fin 490→ℤ,MvPolynomial.eval v∘P=atlas75FullActual φ U I W hu hi hw hw' x T L basis i v:=by
 by_cases hi':i.val<60
 · obtain ⟨G,hG,hEval⟩:=atlas75Gamma_coeff_model_valid φ U I W hu hi hw hw' x T L basis
   obtain ⟨P,hP,hPEval⟩:=atlas75Stage_coeff_model ⟨i.val,hi'⟩ G hG
   refine ⟨P,hP,?_⟩
   intro v
   have hv:err (quadMap (MvPolynomial.eval v) G)=0:=by rw [hEval];exact atlasLiteral_v2_valid φ U I W hu hi hw hw' x T L basis (atlas75Gamma v)
   calc
     _=atlas75Stage ⟨i.val,hi'⟩ (quadMap (MvPolynomial.eval v) G) hv (atlas75Tail v):=hPEval v hv
     _=atlas75Stage ⟨i.val,hi'⟩ (atlasLiteral_v2 x T L (atlas75Gamma v)) (atlasLiteral_v2_valid φ U I W hu hi hw hw' x T L basis (atlas75Gamma v)) (atlas75Tail v):=atlas75Stage_congr _ (hEval v) _ _ _
     _=_:=by unfold atlas75FullActual atlas75FullFromGamma;rw [dif_pos hi']
 · refine ⟨atlas75LineP ⟨i.val-60,by omega⟩,atlas75LineP_cube _,?_⟩
   intro v
   rw [atlas75LineP_eval]
   unfold atlas75FullActual atlas75FullFromGamma
   rw [dif_neg hi']
#print axioms atlas75LineP_eval
#print axioms atlas75Stage_coeff_model
#print axioms atlas75FullActual_coeff_model
end
end AtlasD6SourceMultiCRT
