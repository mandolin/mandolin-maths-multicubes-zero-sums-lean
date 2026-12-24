import D6CleanActualFibreInputs
namespace AtlasD6PortLocality
open D6FormalActualPorts
variable {I A:Type*}[Fintype I][CommRing A]
def Agree (S:I→Prop)(d e:I→A):Prop:=∀ i,S i→d i=e i
def DenSupport (S:I→Prop)(p:Port I A):Prop:=∀ i,¬ S i→p.den i=0
def Local (S:I→Prop)(f:(I→A)→Port I A):Prop:=
 (∀d,DenSupport S (f d)) ∧ ∀ d e,Agree S d e→f d=f e
lemma den_const (S:I→Prop)(a:A):DenSupport S (pConst (I:=I) a):=by intro i hi;rfl
lemma const_local (S:I→Prop)(a:A):Local S (fun _=>pConst a):=⟨fun _=>den_const _ _,fun _ _ _=>rfl⟩
lemma mul_support {S:I→Prop}{p q:Port I A}(hp:DenSupport S p)(hq:DenSupport S q):DenSupport S (pMul p q):=by
 intro i hi; simp [pMul,hp i hi,hq i hi]
lemma neg_support {S:I→Prop}{p:Port I A}(hp:DenSupport S p):DenSupport S (pNeg p):=hp
lemma pow_support {S:I→Prop}{p:Port I A}(hp:DenSupport S p)(n:Nat):DenSupport S (pPow p n):=by
 intro i hi;simp [pPow,hp i hi]
lemma add_support (d:I→A){S:I→Prop}{p q:Port I A}(hp:DenSupport S p)(hq:DenSupport S q):DenSupport S (pAdd d p q):=by
 intro i hi;simp [pAdd,hp i hi,hq i hi]
lemma m_agree {S:I→Prop}{d e:I→A}(h:Agree S d e)(b:I→Nat)(hb:∀i,¬S i→b i=0):m d b=m e b := by
 classical
 unfold m
 apply Finset.prod_congr rfl;intro i _
 by_cases hi:S i
 · rw [h i hi]
 · rw [hb i hi,pow_zero,pow_zero]
lemma flat_agree {S:I→Prop}{d e:I→A}(h:Agree S d e)(p:Port I A)(b:I→Nat)(hb:∀i,¬S i→b i=0):
 flat d p b=flat e p b := by
 unfold flat
 rw [m_agree h _ (by intro i hi;simp [hb i hi])]
lemma add_agree {S:I→Prop}{d e:I→A}(h:Agree S d e){p q:Port I A}(hp:DenSupport S p)(hq:DenSupport S q):pAdd d p q=pAdd e p q := by
 unfold pAdd
 dsimp only
 have hb : ∀i,¬S i→max (p.den i) (q.den i)=0 := by intro i hi;simp [hp i hi,hq i hi]
 rw [flat_agree h p _ hb,flat_agree h q _ hb]
lemma mul_local {S:I→Prop}{f g:(I→A)→Port I A}(hf:Local S f)(hg:Local S g):
 Local S (fun d=>pMul (f d) (g d)) := ⟨fun d=>mul_support (hf.1 d) (hg.1 d),fun d e h=>congrArg₂ pMul (hf.2 d e h) (hg.2 d e h)⟩
lemma neg_local {S:I→Prop}{f:(I→A)→Port I A}(hf:Local S f):
 Local S (fun d=>pNeg (f d)) := ⟨fun d=>neg_support (hf.1 d),fun d e h=>congrArg pNeg (hf.2 d e h)⟩
lemma pow_local {S:I→Prop}{f:(I→A)→Port I A}(hf:Local S f)(n:Nat):
 Local S (fun d=>pPow (f d) n) := ⟨fun d=>pow_support (hf.1 d) n,fun d e h=>congrArg (fun p=>pPow p n) (hf.2 d e h)⟩
lemma add_local {S:I→Prop}{f g:(I→A)→Port I A}(hf:Local S f)(hg:Local S g):
 Local S (fun d=>pAdd d (f d) (g d)) := by
 refine ⟨fun d=>add_support d (hf.1 d) (hg.1 d),?_⟩
 intro d e h
 dsimp only
 rw [hf.2 d e h,hg.2 d e h]
 exact add_agree h (hf.1 e) (hg.1 e)
#print axioms add_local
#print axioms flat_agree
end AtlasD6PortLocality