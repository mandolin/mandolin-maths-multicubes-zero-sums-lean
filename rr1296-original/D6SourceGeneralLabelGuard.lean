import D6SourceGeneralLabelOutput
import D6SourceGenericGuard
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6SourceUniversal AtlasD6SourceExactAudit AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6StageMap AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualStartupValues AtlasD6ActualLowerSession AtlasD6ActualLowerBank AtlasD6ActualNeutral AtlasD6FinalNormalMap AtlasD6ActualIntOutput AtlasD6ActualFinalPoly
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6PhysicalActualELiteral GammaActualAllFixedNat
noncomputable section
def labelStartP:Start PP:=⟨rawP,pQ364,pB364,pBU364,pBI364,peU364,peI364,pointsP⟩
def labelStartQ (v:Fin 364→ℤ):Start ℚ:=⟨rawQ v,q v,b (v137 v),bU (v137 v),bI (v137 v),eU (v137 v),eI (v137 v),P v⟩
lemma evalStart (v:Fin 364→ℤ):mapStart (ev v) labelStartP=labelStartQ v:=by
 unfold labelStartP labelStartQ mapStart
 simp only [evalRaw,evalq,evalb,evalbu,evalbi,evaleu,evalei]
 obtain ⟨hx,hy,hz,he⟩:=evalPoints v
 congr 1
 cases hp:pointsP
 cases hq:P v
 simp only [hp,hq] at hx hy hz he ⊢
 unfold portFourMap
 congr 1 <;> funext j <;> first | exact hx j | exact hy j | exact hz j | exact he j
lemma evReflect (v:Fin 364→ℤ):ScalarReflect (ev v):=⟨scalarSubring,ev_scalar_reflect v⟩
variable (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
def labelGuard:PP:=pQ364*∏ j:Fin 364,labelBank labelStartP x T L j
lemma labelNeutral_roots:∀j:Fin 364,labelBank (labelStartQ neutral) x T L j=1:=by
 intro j
 simp only [labelBank,labelDpFull,labelAllSupport,labelRoot215,labelRoot228,late,dbank,b181,b137,lower,early,labelStartQ]
 simp only [q_neutral,ctrXi,ctrEta,rawQ,neutral]
 norm_num
 norm_num [a171,rawQ,neutral]
lemma evalLabelBank (v:Fin 364→ℤ):ev v∘labelBank labelStartP x T L=labelBank (labelStartQ v) x T L:=by
 rw [labelBank_map labelStartP x T L (ev v) (evReflect v),evalStart]
theorem labelGuard_ne_zero:labelGuard x T L≠0:=by
 have h:ev neutral (labelGuard x T L)=1:=by
   simp only [labelGuard,map_mul,evalq,q_neutral,map_prod]
   have hb (j:Fin 364):ev neutral (labelBank labelStartP x T L j)=1:=(congrFun (evalLabelBank x T L neutral) j).trans (labelNeutral_roots x T L j)
   simp [hb]
 intro hz
 rw [hz,map_zero] at h
 norm_num at h
theorem labelRoots_of_guard (v:Fin 364→ℤ)(h:ev v (labelGuard x T L)≠0):
 q v≠0 ∧ ∀j,labelBank (labelStartQ v) x T L j≠0:=by
 have hb (j:Fin 364):ev v (labelBank labelStartP x T L j)=labelBank (labelStartQ v) x T L j:=congrFun (evalLabelBank x T L v) j
 simp only [labelGuard,map_mul,evalq,map_prod,hb,mul_ne_zero_iff] at h
 exact ⟨h.1,fun j hj=>h.2 (Finset.prod_eq_zero (Finset.mem_univ j) hj)⟩
theorem labelOut_eval (v:Fin 364→ℤ)(negate sg:Bool)(k:Nat):
 tupleMap (ev v) (labelOut labelStartP x T L negate sg k)=labelOut (labelStartQ v) x T L negate sg k:=by
 rw [labelOut_map labelStartP x T L (ev v) (evReflect v),evalStart]
#print axioms labelGuard_ne_zero
#print axioms labelOut_eval
end
end AtlasD6SourceLabel
