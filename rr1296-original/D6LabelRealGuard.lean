import D6LabelRootBank
import D6CleanTag1IntegerAllInputs
set_option linter.all false
namespace AtlasD6LabelRealGuard
open AtlasD6LabelRootBank AtlasD6LabelRootSupport AtlasD6UniversalStart AtlasD6UniversalBank
open AtlasD6PolyEmbed364 AtlasD6ActualNeutral AtlasD6ExactStartAdapter AtlasD6ActualIntegerAllInputs AtlasD6ActualLowerBank AtlasD6Tag1Ungarded AtlasD6DenseSpecialization
open AtlasD6GenericLabelPacks D6Tag1ActualCRT GammaActualAllFixedNat
noncomputable section
def lb (x:Tag)(B:Fin (msize x.n)→Fin 24→Fin 6→ℤ):Fin 364→PP:=lbank x B Pstart
def lg (x:Tag)(B:Fin (msize x.n)→Fin 24→Fin 6→ℤ):PP:=∏ j:Fin 364,lb x B j
lemma eval_lb (x:Tag)(B:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(v:Fin 364→ℤ):
 ev v∘lb x B=lbank x B (Qstart v):=by
 unfold lb
 rw [lbank_map,evalStart]
lemma lbank_neutral (x:Tag)(B:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(j:Fin 364):
 lbank x B (Qstart neutral) j=1:=by
 simp only [lbank,ldp,dbank,b181,b137,lsupportBank,lroot215,lroot228,late,lower,early,Qstart,q_neutral,ctrEta,ctrXi,AtlasD6ActualLowerSession.rawQ,neutral]
 norm_num
 norm_num [a171,AtlasD6ActualLowerSession.rawQ,neutral]
lemma eval_lg_neutral (x:Tag)(B:Fin (msize x.n)→Fin 24→Fin 6→ℤ):ev neutral (lg x B)=1:=by
 simp only [lg,map_prod]
 have h:∀j,ev neutral (lb x B j)=1:=fun j=>(congrFun (eval_lb x B neutral) j).trans (lbank_neutral x B j)
 simp only [h,Finset.prod_const_one]
theorem lg_ne_zero (x:Tag)(B:Fin (msize x.n)→Fin 24→Fin 6→ℤ):lg x B≠0:=by
 intro h
 have he:=eval_lg_neutral x B
 rw [h,map_zero] at he
 norm_num at he
theorem actual_label_specialize (x:Tag)(B:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(p:PP)
 (H:∀v:Fin 364→ℤ,(∀j,lbank x B (Qstart v) j≠0)→ev v p=0):p=0:=by
 apply guard_grid_zero p (lg x B) (lg_ne_zero x B)
 intro v hv
 apply H
 intro j hj
 apply hv
 simp only [lg,map_prod]
 have hf:=congrFun (eval_lb x B v) j
 exact Finset.prod_eq_zero (Finset.mem_univ j) (hf.trans hj)
#print axioms lbank_neutral
#print axioms actual_label_specialize
end
end AtlasD6LabelRealGuard