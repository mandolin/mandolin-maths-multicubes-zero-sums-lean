import D6GammaActualFrontLane
import D6GammaActualSplitLane
namespace AtlasD6GammaSourceMap
open AtlasD6GammaLanes AtlasD6GammaExpression AtlasD6GammaJoint
variable {K A:Type*}[CommRing K][CommRing A]
def cm (φ:K→+*A)(c:Ctx K):Ctx A:=⟨φ c.x,φ c.w0,φ c.V,φ c.n,φ c.w⟩
def jm (φ:K→+*A)(j:J K):J A:=⟨φ j.a0,φ j.a1,φ j.a2,φ j.e⟩
def pm (φ:K→+*A)(p:Pair K):Pair A:=⟨jm φ p.a,jm φ p.b,φ p.e⟩
@[simp] lemma jrem_map (φ:K→+*A)(c:Ctx K)(p:J K):φ (jrem c p)=jrem (cm φ c) (jm φ p):=by simp [jrem,cm,jm]
@[simp] lemma jval_map (φ:K→+*A)(c:Ctx K)(p:J K):φ (jval c p)=jval (cm φ c) (jm φ p):=by simp [jval,cm,jm,jrem]
@[simp] lemma jm_zero (φ:K→+*A):jm φ jzero=jzero:=by simp [jm,jzero]
@[simp] lemma jm_add (φ:K→+*A)(p q:J K):jm φ (jadd p q)=jadd (jm φ p) (jm φ q):=by simp [jm,jadd]
@[simp] lemma jm_neg (φ:K→+*A)(p:J K):jm φ (jneg p)=jneg (jm φ p):=by simp [jm,jneg]
@[simp] lemma jm_scale (φ:K→+*A)(s:K)(p:J K):jm φ (jscale s p)=jscale (φ s) (jm φ p):=by simp [jm,jscale]
@[simp] lemma jm_mul (φ:K→+*A)(c:Ctx K)(p q:J K):
 jm φ (jmul c p q)=jmul (cm φ c) (jm φ p) (jm φ q):=by simp [jm,jmul,cm,jval,jrem]
@[simp] lemma pm_zero (φ:K→+*A):pm φ pzero=pzero:=by simp [pm,pzero]
@[simp] lemma pm_add (φ:K→+*A)(p q:Pair K):pm φ (padd p q)=padd (pm φ p) (pm φ q):=by simp [pm,padd]
@[simp] lemma pm_neg (φ:K→+*A)(p:Pair K):pm φ (pneg p)=pneg (pm φ p):=by simp [pm,pneg]
@[simp] lemma pm_scale (φ:K→+*A)(s:K)(p:Pair K):pm φ (pscale s p)=pscale (φ s) (pm φ p):=by simp [pm,pscale]
@[simp] lemma pval_map (φ:K→+*A)(ca cb:Ctx K)(p:Pair K):
 φ (pval ca cb p)=pval (cm φ ca) (cm φ cb) (pm φ p):=by simp [pval,cm,pm]
@[simp] lemma pm_mul (φ:K→+*A)(ca cb:Ctx K)(p q:Pair K):
 pm φ (pmul ca cb p q)=pmul (cm φ ca) (cm φ cb) (pm φ p) (pm φ q):=by
 unfold pmul pm
 dsimp only
 simp [cm,pm]
@[simp] lemma ppow_map (φ:K→+*A)(ca cb:Ctx K)(p:Pair K)(n:Nat):
 pm φ (ppow ca cb p n)=ppow (cm φ ca) (cm φ cb) (pm φ p) n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [ppow,pm_mul,ih]
theorem evalP_map (φ:K→+*A)(ca cb:Ctx K)(x:Fin 7→Pair K)(e:Expr):
 pm φ (evalP ca cb x e)=evalP (cm φ ca) (cm φ cb) (fun i=>pm φ (x i)) e:=by
 induction e <;> simp_all [evalP]
@[simp] lemma quotient_map (φ:K→+*A)(p:Pair K):φ (quotient p)=quotient (pm φ p):=by simp [quotient,pm,jm]
lemma pairInputs_map (φ:K→+*A)(ca cb:Ctx K)(VA VB:Fin 7→J K)(lam mu:K)(shifts:Fin 7→K):
 (fun i=>pm φ (pairInputs ca cb VA VB lam mu shifts i))=
 pairInputs (cm φ ca) (cm φ cb) (fun i=>jm φ (VA i)) (fun i=>jm φ (VB i)) (φ lam) (φ mu) (fun i=>φ (shifts i)):=by
 funext i
 simp [pairInputs,pm,cm]
lemma middle_map (φ:K→+*A)(ca cb:Ctx K)(VA VB:Fin 7→J K)(lam mu:K)(shifts:Fin 7→K):
 (fun i=>pm φ (middle ca cb VA VB lam mu shifts i))=
 middle (cm φ ca) (cm φ cb) (fun i=>jm φ (VA i)) (fun i=>jm φ (VB i)) (φ lam) (φ mu) (fun i=>φ (shifts i)):=by
 funext i
 unfold middle
 rw [evalP_map,pairInputs_map]
#print axioms middle_map
end AtlasD6GammaSourceMap