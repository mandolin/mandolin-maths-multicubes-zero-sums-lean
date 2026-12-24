import D6SourceMultiRawPolySources
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6PolyEmbed364 AtlasD6PortMap AtlasD6SourceRootRelabel
open D6FormalActualPorts GammaActualAllFixedNat
noncomputable section
variable {m:Nat}
def multiLocalQP (i:Fin m):MultiPP m:=localRawRename i labelStartP.q
def multiLocalBankP (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(i:Fin m):Fin 364→MultiPP m:=
 localRawRename i∘labelBank labelStartP x T L
def multiLocalDP (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(i:Fin m)(negate:Bool):Fin 10→Port (MultiBank m) (MultiPP m):=
 portRelabel (localBankIn i)∘portMap (localRawRename i)∘ labelLateD labelStartP x T L (labelBank labelStartP x T L) negate
def multiLocalYP (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(i:Fin m)(negate:Bool):Fin 9→Port (MultiBank m) (MultiPP m):=
 portRelabel (localBankIn i)∘portMap (localRawRename i)∘ labelLateY labelStartP x T L (labelBank labelStartP x T L) negate
def multiLocalEP (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(i:Fin m)(negate:Bool):Fin 9→Port (MultiBank m) (MultiPP m):=
 portRelabel (localBankIn i)∘portMap (localRawRename i)∘ labelLateE labelStartP x T L (labelBank labelStartP x T L) negate
lemma multiLocalQP_eval (v:MultiRaw m→ℤ)(i:Fin m):
 multiEv v (multiLocalQP i)=q (localRawRead v i):=by
 unfold multiLocalQP
 change ((multiEv v).comp (localRawRename i)) labelStartP.q=_
 rw [multiEv_rename]
 exact congrArg AtlasD6UniversalStart.Start.q (evalStart (localRawRead v i))
lemma multiLocalBankP_eval (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:MultiRaw m→ℤ)(i:Fin m):
 multiEv v∘multiLocalBankP x T L i=ldActual x T L (localRawRead v i):=by
 funext j
 change ((multiEv v).comp (localRawRename i)) (labelBank labelStartP x T L j)=_
 rw [multiEv_rename]
 exact congrFun (evalLabelBank x T L (localRawRead v i)) j
lemma multiLocalDP_eval (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:MultiRaw m→ℤ)(i:Fin m)(negate:Bool):
 portMap (multiEv v)∘multiLocalDP x T L i negate=
 portRelabel (localBankIn i)∘labelLateD (labelStartQ (localRawRead v i)) x T L (ldActual x T L (localRawRead v i)) negate:=by
 funext k
 simp only [Function.comp_apply,multiLocalDP,portRelabel_map_comm,portMap_comp_multi,multiEv_rename]
 congr 1
 have h:=labelLateD_map labelStartP x T L (ev (localRawRead v i)) (evReflect (localRawRead v i)) (labelBank labelStartP x T L) negate
 rw [evalStart,evalLabelBank] at h
 exact congrFun h k
lemma multiLocalYP_eval (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:MultiRaw m→ℤ)(i:Fin m)(negate:Bool):
 portMap (multiEv v)∘multiLocalYP x T L i negate=
 portRelabel (localBankIn i)∘labelLateY (labelStartQ (localRawRead v i)) x T L (ldActual x T L (localRawRead v i)) negate:=by
 funext k
 simp only [Function.comp_apply,multiLocalYP,portRelabel_map_comm,portMap_comp_multi,multiEv_rename]
 congr 1
 have h:=labelLateY_map labelStartP x T L (ev (localRawRead v i)) (evReflect (localRawRead v i)) (labelBank labelStartP x T L) negate
 rw [evalStart,evalLabelBank] at h
 exact congrFun h k
lemma multiLocalEP_eval (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:MultiRaw m→ℤ)(i:Fin m)(negate:Bool):
 portMap (multiEv v)∘multiLocalEP x T L i negate=
 portRelabel (localBankIn i)∘labelLateE (labelStartQ (localRawRead v i)) x T L (ldActual x T L (localRawRead v i)) negate:=by
 funext k
 simp only [Function.comp_apply,multiLocalEP,portRelabel_map_comm,portMap_comp_multi,multiEv_rename]
 congr 1
 have h:=labelLateE_map labelStartP x T L (ev (localRawRead v i)) (evReflect (localRawRead v i)) (labelBank labelStartP x T L) negate
 rw [evalStart,evalLabelBank] at h
 exact congrFun h k
#print axioms multiLocalQP_eval
#print axioms multiLocalBankP_eval
#print axioms multiLocalDP_eval
#print axioms multiLocalYP_eval
#print axioms multiLocalEP_eval
end
end AtlasD6SourceMultiCRT
