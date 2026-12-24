import D6GammaPure
namespace AtlasD6GammaJoint
open AtlasD6GammaLanes AtlasD6GammaExpression AtlasD6GammaWeights AtlasD6GammaRawFirst AtlasD6GammaPure
variable {K L:Type*}[CommRing K][CommRing L]
def WT:Fin 7→Nat:=![1,2,2,1,3,2,1]
lemma wt0:WT 0=1:=rfl
lemma wt1:WT 1=2:=rfl
lemma wt2:WT 2=2:=rfl
lemma wt3:WT 3=1:=rfl
lemma wt4:WT 4=3:=rfl
lemma wt5:WT 5=2:=rfl
lemma wt6:WT 6=1:=rfl
def pairInputs (ca cb:Ctx K)(VA VB:Fin 7→J K)(lam mu:K)(shifts:Fin 7→K):Fin 7→Pair K:=
 fun i=>⟨jscale (cb.n^(WT i-1)*lam^(WT i)) (VA i),jscale (ca.n^(WT i-1)*mu^(WT i)) (VB i),shifts i⟩
lemma readA_inputs (φ:K→+*L)(u:L)(ca cb:Ctx K)(VA VB:Fin 7→J K)(lam mu:K)(shifts:Fin 7→K)(i:Fin 7):
 readA φ u cb (pairInputs ca cb VA VB lam mu shifts i)=(φ cb.n*φ lam)^(WT i)*pureRead φ u (VA i):=by
 unfold readA pairInputs
 rw [pureScale,map_mul,map_pow,map_pow]
 fin_cases i <;> simp [WT] <;> ring
lemma readB_inputs (φ:K→+*L)(u:L)(ca cb:Ctx K)(VA VB:Fin 7→J K)(lam mu:K)(shifts:Fin 7→K)(i:Fin 7):
 readB φ u ca (pairInputs ca cb VA VB lam mu shifts i)=(φ ca.n*φ mu)^(WT i)*pureRead φ u (VB i):=by
 unfold readB pairInputs
 rw [pureScale,map_mul,map_pow,map_pow]
 fin_cases i <;> simp [WT] <;> ring
def pureFirst (φ:K→+*L)(u:L)(V:Fin 7→J K):Fin 5→L:=
 rawFirst (pureRead φ u (V 0)) (pureRead φ u (V 1)) (pureRead φ u (V 2)) (pureRead φ u (V 3)) (pureRead φ u (V 4)) (pureRead φ u (V 5)) (pureRead φ u (V 6))
def middle (ca cb:Ctx K)(VA VB:Fin 7→J K)(lam mu:K)(shifts:Fin 7→K):Fin 5→Pair K:=
 fun i=>evalP ca cb (pairInputs ca cb VA VB lam mu shifts) (rawExpr i)
lemma readA_middle (φ:K→+*L)(u:L)(ca cb:Ctx K)(VA VB:Fin 7→J K)(lam mu:K)(shifts:Fin 7→K)(ha:u^3=φ ca.V):
 (fun i=>readA φ u cb (middle ca cb VA VB lam mu shifts i))=fun i=>(φ cb.n*φ lam)^44*pureFirst φ u VA i:=by
 unfold middle
 rw [readA_raw _ _ _ _ _ ha]
 simp only [readA_inputs,wt0,wt1,wt2,wt3,wt4,wt5,wt6]
 unfold pureFirst
 have h:=rawFirst_weighted (φ cb.n*φ lam) (pureRead φ u (VA 0)) (pureRead φ u (VA 1)) (pureRead φ u (VA 2)) (pureRead φ u (VA 3)) (pureRead φ u (VA 4)) (pureRead φ u (VA 5)) (pureRead φ u (VA 6))
 simpa only [pow_one] using h
lemma readB_middle (φ:K→+*L)(u:L)(ca cb:Ctx K)(VA VB:Fin 7→J K)(lam mu:K)(shifts:Fin 7→K)(hb:u^3=φ cb.V):
 (fun i=>readB φ u ca (middle ca cb VA VB lam mu shifts i))=fun i=>(φ ca.n*φ mu)^44*pureFirst φ u VB i:=by
 unfold middle
 rw [readB_raw _ _ _ _ _ hb]
 simp only [readB_inputs,wt0,wt1,wt2,wt3,wt4,wt5,wt6]
 unfold pureFirst
 have h:=rawFirst_weighted (φ ca.n*φ mu) (pureRead φ u (VB 0)) (pureRead φ u (VB 1)) (pureRead φ u (VB 2)) (pureRead φ u (VB 3)) (pureRead φ u (VB 4)) (pureRead φ u (VB 5)) (pureRead φ u (VB 6))
 simpa only [pow_one] using h
lemma pure_unscale [NoZeroDivisors K](s:K)(a:J K)(hs:s≠0)(h:PureZero (jscale s a)):PureZero a:=by
 obtain ⟨h0,h1,h2⟩:=h
 exact ⟨(mul_eq_zero.mp h0).resolve_left hs,(mul_eq_zero.mp h1).resolve_left hs,(mul_eq_zero.mp h2).resolve_left hs⟩
open AdjoinRoot
lemma pureA_zero [Nontrivial K][NoZeroDivisors K](ca cb:Ctx K)(VA VB:Fin 7→J K)(lam mu:K)(shifts:Fin 7→K)
 (hA:pureFirst (of (cubic ca.V)) (root (cubic ca.V)) VA=0)(hn:cb.n≠0)(i:Fin 5):
 PureZero (middle ca cb VA VB lam mu shifts i).a:=by
 let φ:=of (cubic ca.V)
 let u:=root (cubic ca.V)
 have h:=congrFun (readA_middle φ u ca cb VA VB lam mu shifts (root_cube ca.V)) i
 change pureFirst φ u VA=0 at hA
 rw [hA,Pi.zero_apply,mul_zero] at h
 apply pure_unscale cb.n _ hn
 apply universal_pure_zero ca.V
 rw [pureScale]
 exact h
lemma pureB_zero [Nontrivial K][NoZeroDivisors K](ca cb:Ctx K)(VA VB:Fin 7→J K)(lam mu:K)(shifts:Fin 7→K)
 (hB:pureFirst (of (cubic cb.V)) (root (cubic cb.V)) VB=0)(hn:ca.n≠0)(i:Fin 5):
 PureZero (middle ca cb VA VB lam mu shifts i).b:=by
 let φ:=of (cubic cb.V)
 let u:=root (cubic cb.V)
 have h:=congrFun (readB_middle φ u ca cb VA VB lam mu shifts (root_cube cb.V)) i
 change pureFirst φ u VB=0 at hB
 rw [hB,Pi.zero_apply,mul_zero] at h
 apply pure_unscale ca.n _ hn
 apply universal_pure_zero cb.V
 rw [pureScale]
 exact h
def jointOut (ca cb:Ctx K)(VA VB:Fin 7→J K)(lam mu t a1 tail:K)(shifts:Fin 7→K):Fin 5→K:=
 fun i=>tail*AtlasD6GammaFinal.final t (pval ca cb (pairInputs ca cb VA VB lam mu shifts 0)) a1 (fun k=>quotient (middle ca cb VA VB lam mu shifts k)) i
theorem jointOut_cube [Nontrivial K][NoZeroDivisors K](ca cb:Ctx K)(VA VB:Fin 7→J K)(lam mu t a1 tail:K)(shifts:Fin 7→K)
 (ha:ca.x^3=ca.V+ca.n*ca.w)(hb:cb.x^3=cb.V+cb.n*cb.w)
 (hA:pureFirst (of (cubic ca.V)) (root (cubic ca.V)) VA=0)
 (hB:pureFirst (of (cubic cb.V)) (root (cubic cb.V)) VB=0)
 (hn:ca.n*cb.n≠0):
 sumCube (jointOut ca cb VA VB lam mu t a1 tail shifts)=0:=by
 have hna:ca.n≠0:=by intro h;exact hn (by rw [h,zero_mul])
 have hnb:cb.n≠0:=by intro h;exact hn (by rw [h,mul_zero])
 have hval:sumCube (fun i=>pval ca cb (middle ca cb VA VB lam mu shifts i))=0:=rawExpr_pair_cube ca cb _ ha hb
 have ha':∀i,PureZero (middle ca cb VA VB lam mu shifts i).a:=pureA_zero ca cb VA VB lam mu shifts hA hnb
 have hb':∀i,PureZero (middle ca cb VA VB lam mu shifts i).b:=pureB_zero ca cb VA VB lam mu shifts hB hna
 have hq:=quotient_cube ca cb (middle ca cb VA VB lam mu shifts) ha' hb' hval hn
 exact AtlasD6GammaFinal.scaled_final_cube _ _ _ _ _ hq
#print axioms jointOut_cube
end AtlasD6GammaJoint
