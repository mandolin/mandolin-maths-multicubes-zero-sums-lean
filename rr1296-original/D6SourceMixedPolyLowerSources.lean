import D6SourceMixedLowerRead
import D6SourceMultiPolyLowerSources
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6PolyEmbed364 AtlasD6PortMap AtlasD6SourceRootRelabel
open D6FormalActualPorts GammaActualAllFixedNat
noncomputable section
variable {m:Nat}
def mixedLocalBankP (z:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(i:Fin m):Fin 364→MultiPP m:=
 localRawRename i∘mixedBank labelStartP z x T L
def mixedLocalDP (z:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(i:Fin m)(negate:Bool):Fin 10→Port (MultiBank m) (MultiPP m):=
 portRelabel (localBankIn i)∘portMap (localRawRename i)∘ mixedLateD labelStartP z x T L (mixedBank labelStartP z x T L) negate
def mixedLocalYP (z:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(i:Fin m)(negate:Bool):Fin 9→Port (MultiBank m) (MultiPP m):=
 portRelabel (localBankIn i)∘portMap (localRawRename i)∘ mixedLateY labelStartP z x T L (mixedBank labelStartP z x T L) negate
def mixedLocalEP (z:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(i:Fin m)(negate:Bool):Fin 9→Port (MultiBank m) (MultiPP m):=
 portRelabel (localBankIn i)∘portMap (localRawRename i)∘ mixedLateE labelStartP z x T L (mixedBank labelStartP z x T L) negate
lemma evalMixedBank (z:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):
 ev v∘mixedBank labelStartP z x T L=mdActual z x T L v:=by
 unfold mdActual
 rw [mixedBank_map labelStartP z x T L (ev v) (evReflect v),evalStart]
lemma mixedLocalBankP_eval (z:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:MultiRaw m→ℤ)(i:Fin m):
 multiEv v∘mixedLocalBankP z x T L i=mdActual z x T L (localRawRead v i):=by
 funext j
 change ((multiEv v).comp (localRawRename i)) (mixedBank labelStartP z x T L j)=_
 rw [multiEv_rename]
 exact congrFun (evalMixedBank z x T L (localRawRead v i)) j
lemma mixedLocalDP_eval (z:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:MultiRaw m→ℤ)(i:Fin m)(negate:Bool):
 portMap (multiEv v)∘mixedLocalDP z x T L i negate=
 portRelabel (localBankIn i)∘mixedLateD (labelStartQ (localRawRead v i)) z x T L (mdActual z x T L (localRawRead v i)) negate:=by
 funext k
 simp only [Function.comp_apply,mixedLocalDP,portRelabel_map_comm,portMap_comp_multi,multiEv_rename]
 congr 1
 have h:=mixedLateD_map labelStartP z x T L (ev (localRawRead v i)) (evReflect (localRawRead v i)) (mixedBank labelStartP z x T L) negate
 rw [evalStart,evalMixedBank] at h
 exact congrFun h k
lemma mixedLocalYP_eval (z:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:MultiRaw m→ℤ)(i:Fin m)(negate:Bool):
 portMap (multiEv v)∘mixedLocalYP z x T L i negate=
 portRelabel (localBankIn i)∘mixedLateY (labelStartQ (localRawRead v i)) z x T L (mdActual z x T L (localRawRead v i)) negate:=by
 funext k
 simp only [Function.comp_apply,mixedLocalYP,portRelabel_map_comm,portMap_comp_multi,multiEv_rename]
 congr 1
 have h:=mixedLateY_map labelStartP z x T L (ev (localRawRead v i)) (evReflect (localRawRead v i)) (mixedBank labelStartP z x T L) negate
 rw [evalStart,evalMixedBank] at h
 exact congrFun h k
lemma mixedLocalEP_eval (z:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:MultiRaw m→ℤ)(i:Fin m)(negate:Bool):
 portMap (multiEv v)∘mixedLocalEP z x T L i negate=
 portRelabel (localBankIn i)∘mixedLateE (labelStartQ (localRawRead v i)) z x T L (mdActual z x T L (localRawRead v i)) negate:=by
 funext k
 simp only [Function.comp_apply,mixedLocalEP,portRelabel_map_comm,portMap_comp_multi,multiEv_rename]
 congr 1
 have h:=mixedLateE_map labelStartP z x T L (ev (localRawRead v i)) (evReflect (localRawRead v i)) (mixedBank labelStartP z x T L) negate
 rw [evalStart,evalMixedBank] at h
 exact congrFun h k

#print axioms mixedLocalBankP_eval
#print axioms mixedLocalDP_eval
#print axioms mixedLocalYP_eval
#print axioms mixedLocalEP_eval
end
end AtlasD6SourceMultiCRT

