import D6SourceZeroTagBank
import D6SourceGeneralLabelGuard
import D6SourceGenericGuard
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6SourceUniversal AtlasD6SourceExactAudit AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6StageMap AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualStartupValues AtlasD6ActualLowerSession AtlasD6ActualLowerBank AtlasD6ActualNeutral AtlasD6FinalNormalMap AtlasD6ActualIntOutput AtlasD6ActualFinalPoly
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6PhysicalActualELiteral GammaActualAllFixedNat
noncomputable section
def zeroGuard:PP:=pQ364*∏ j:Fin 364,zeroBank labelStartP j
lemma zeroNeutral_roots:∀j:Fin 364,zeroBank (labelStartQ neutral) j=1:=by
 intro j
 simp only [zeroBank,zeroDpFull,zeroAllSupport,zeroRoot215,zeroRoot228,late,dbank,b181,b137,lower,early,labelStartQ]
 simp only [q_neutral,ctrXi,ctrEta,rawQ,neutral]
 norm_num
 norm_num [a171,rawQ,neutral]
lemma evalZeroBank (v:Fin 364→ℤ):ev v∘zeroBank labelStartP=zeroBank (labelStartQ v):=by
 rw [zeroBank_map labelStartP (ev v),evalStart]
theorem zeroGuard_ne_zero:zeroGuard≠0:=by
 have h:ev neutral (zeroGuard)=1:=by
   simp only [zeroGuard,map_mul,evalq,q_neutral,map_prod]
   have hb (j:Fin 364):ev neutral (zeroBank labelStartP j)=1:=(congrFun (evalZeroBank neutral) j).trans (zeroNeutral_roots j)
   simp [hb]
 intro hz
 rw [hz,map_zero] at h
 norm_num at h
theorem zeroRoots_of_guard (v:Fin 364→ℤ)(h:ev v (zeroGuard)≠0):
 q v≠0 ∧ ∀j,zeroBank (labelStartQ v) j≠0:=by
 have hb (j:Fin 364):ev v (zeroBank labelStartP j)=zeroBank (labelStartQ v) j:=congrFun (evalZeroBank v) j
 simp only [zeroGuard,map_mul,evalq,map_prod,hb,mul_ne_zero_iff] at h
 exact ⟨h.1,fun j hj=>h.2 (Finset.prod_eq_zero (Finset.mem_univ j) hj)⟩

theorem zeroSimpleRoots (s:Start ℚ):
 zeroBank s 217=s.raw 217+s.raw 218*s.q ∧
 zeroBank s 230=s.raw 230+s.raw 231*s.q ∧
 zeroBank s 241=s.raw 241+s.raw 242*s.q ∧
 zeroBank s 252=s.raw 252+s.raw 253*s.q ∧
 zeroBank s 274=ctrEta s.raw+ctrXi s.raw*s.q:=by
 simp [zeroBank,zeroDpFull,zeroAllSupport,zeroRoot215,zeroRoot228,late,dbank,b181,b137,lower,early]
#print axioms zeroSimpleRoots
#print axioms zeroGuard_ne_zero
end
end AtlasD6SourceLabel
