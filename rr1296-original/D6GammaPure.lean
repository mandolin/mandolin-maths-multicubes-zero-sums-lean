import D6GammaWeights
namespace AtlasD6GammaPure
open AtlasD6GammaLanes AtlasD6GammaExpression AtlasD6GammaWeights AtlasD6GammaRawFirst
variable {K L:Type*}[CommRing K][CommRing L]
def pureRead (φ:K→+*L)(u:L)(a:J K):L:=φ a.a0+u*(φ a.a1+u*φ a.a2)
lemma pureAdd (φ:K→+*L)(u:L)(a b:J K):pureRead φ u (jadd a b)=pureRead φ u a+pureRead φ u b:=by
 simp only [pureRead,jadd,map_add];ring
lemma pureNeg (φ:K→+*L)(u:L)(a:J K):pureRead φ u (jneg a)= -pureRead φ u a:=by
 simp only [pureRead,jneg,map_neg];ring
lemma pureScale (φ:K→+*L)(u:L)(k:K)(a:J K):pureRead φ u (jscale k a)=φ k*pureRead φ u a:=by
 simp only [pureRead,jscale,map_mul];ring
lemma pureZero (φ:K→+*L)(u:L):pureRead φ u (jzero:J K)=0:=by simp [pureRead,jzero]
lemma pureMul (φ:K→+*L)(u:L)(c:Ctx K)(a b:J K)(h:u^3=φ c.V):
 pureRead φ u (jmul c a b)=pureRead φ u a*pureRead φ u b:=by
 simp only [pureRead,jmul,map_add,map_mul]
 linear_combination -(φ a.a1*φ b.a2+φ a.a2*φ b.a1+u*φ a.a2*φ b.a2)*h
def readA (φ:K→+*L)(u:L)(cb:Ctx K)(p:Pair K):L:=φ cb.n*pureRead φ u p.a
def readB (φ:K→+*L)(u:L)(ca:Ctx K)(p:Pair K):L:=φ ca.n*pureRead φ u p.b
lemma readA_add (φ:K→+*L)(u:L)(cb:Ctx K)(p q:Pair K):readA φ u cb (padd p q)=readA φ u cb p+readA φ u cb q:=by
 unfold readA padd;rw [pureAdd];ring
lemma readB_add (φ:K→+*L)(u:L)(ca:Ctx K)(p q:Pair K):readB φ u ca (padd p q)=readB φ u ca p+readB φ u ca q:=by
 unfold readB padd;rw [pureAdd];ring
lemma readA_mul (φ:K→+*L)(u:L)(ca cb:Ctx K)(p q:Pair K)(ha:u^3=φ ca.V):
 readA φ u cb (pmul ca cb p q)=readA φ u cb p*readA φ u cb q:=by
 unfold readA pmul;dsimp only
 rw [pureScale,pureMul _ _ _ _ _ ha]
 ring
lemma readB_mul (φ:K→+*L)(u:L)(ca cb:Ctx K)(p q:Pair K)(hb:u^3=φ cb.V):
 readB φ u ca (pmul ca cb p q)=readB φ u ca p*readB φ u ca q:=by
 unfold readB pmul;dsimp only
 rw [pureScale,pureMul _ _ _ _ _ hb]
 ring
lemma readA_pow (φ:K→+*L)(u:L)(ca cb:Ctx K)(p:Pair K)(ha:u^3=φ ca.V)(n:Nat):
 readA φ u cb (ppow ca cb p n)=readA φ u cb p^(n+1):=by
 induction n with
 | zero=>simp [ppow]
 | succ n ih=>
  rw [ppow,readA_mul _ _ _ _ _ _ ha,ih]
  exact (pow_succ _ (n+1)).symm
lemma readB_pow (φ:K→+*L)(u:L)(ca cb:Ctx K)(p:Pair K)(hb:u^3=φ cb.V)(n:Nat):
 readB φ u ca (ppow ca cb p n)=readB φ u ca p^(n+1):=by
 induction n with
 | zero=>simp [ppow]
 | succ n ih=>
  rw [ppow,readB_mul _ _ _ _ _ _ hb,ih]
  exact (pow_succ _ (n+1)).symm
lemma readA_eval (φ:K→+*L)(u:L)(ca cb:Ctx K)(x:Fin 7→Pair K)(ha:u^3=φ ca.V)(e:Expr):
 readA φ u cb (evalP ca cb x e)=eval (fun i=>readA φ u cb (x i)) e:=by
 induction e with
 | var i=>rfl
 | zero=>simp [evalP,eval,readA,pzero,pureZero]
 | plus a b ia ib=>simp only [evalP,eval,readA_add,ia,ib]
 | neg a ia=>rw [evalP,eval,←ia];simp [readA,pneg,pureNeg]
 | times a b ia ib=>simp only [evalP,eval,readA_mul _ _ _ _ _ _ ha,ia,ib]
 | scale k a ia=>rw [evalP,eval,←ia];simp [readA,pscale,pureScale,map_intCast];ring
 | power n a ia=>simp only [evalP,eval,readA_pow _ _ _ _ _ ha,ia]
lemma readB_eval (φ:K→+*L)(u:L)(ca cb:Ctx K)(x:Fin 7→Pair K)(hb:u^3=φ cb.V)(e:Expr):
 readB φ u ca (evalP ca cb x e)=eval (fun i=>readB φ u ca (x i)) e:=by
 induction e with
 | var i=>rfl
 | zero=>simp [evalP,eval,readB,pzero,pureZero]
 | plus a b ia ib=>simp only [evalP,eval,readB_add,ia,ib]
 | neg a ia=>rw [evalP,eval,←ia];simp [readB,pneg,pureNeg]
 | times a b ia ib=>simp only [evalP,eval,readB_mul _ _ _ _ _ _ hb,ia,ib]
 | scale k a ia=>rw [evalP,eval,←ia];simp [readB,pscale,pureScale,map_intCast];ring
 | power n a ia=>simp only [evalP,eval,readB_pow _ _ _ _ _ hb,ia]
theorem readA_raw (φ:K→+*L)(u:L)(ca cb:Ctx K)(x:Fin 7→Pair K)(ha:u^3=φ ca.V):
 (fun i=>readA φ u cb (evalP ca cb x (rawExpr i)))=rawFirst (readA φ u cb (x 0)) (readA φ u cb (x 1)) (readA φ u cb (x 2)) (readA φ u cb (x 3)) (readA φ u cb (x 4)) (readA φ u cb (x 5)) (readA φ u cb (x 6)):=by
 simp_rw [readA_eval _ _ _ _ _ ha]
 exact rawExpr_eval _
theorem readB_raw (φ:K→+*L)(u:L)(ca cb:Ctx K)(x:Fin 7→Pair K)(hb:u^3=φ cb.V):
 (fun i=>readB φ u ca (evalP ca cb x (rawExpr i)))=rawFirst (readB φ u ca (x 0)) (readB φ u ca (x 1)) (readB φ u ca (x 2)) (readB φ u ca (x 3)) (readB φ u ca (x 4)) (readB φ u ca (x 5)) (readB φ u ca (x 6)):=by
 simp_rw [readB_eval _ _ _ _ _ hb]
 exact rawExpr_eval _
open Polynomial AdjoinRoot
noncomputable def cubic (V:K):K[X]:=X^3-C V
lemma root_cube (V:K):(root (cubic V))^3=of (cubic V) V:=by
 have h:mk (cubic V) (cubic V)=0:=mk_self
 change mk (cubic V) ((X:K[X])^3-C V)=0 at h
 rw [map_sub,map_pow,mk_X,mk_C] at h
 exact sub_eq_zero.mp h
noncomputable def jpoly (a:J K):K[X]:=C a.a0+X*(C a.a1+X*C a.a2)
lemma jpoly_degree [Nontrivial K](a:J K): (jpoly a).natDegree≤2:=by
 unfold jpoly
 apply natDegree_add_le_of_degree_le
 · rw [natDegree_C];omega
 · calc
    _≤X.natDegree+(C a.a1+X*C a.a2).natDegree:=natDegree_mul_le
    _≤2:=by
      rw [natDegree_X]
      have h:(C a.a1+X*C a.a2).natDegree≤1:=by
       apply natDegree_add_le_of_degree_le
       · rw [natDegree_C];omega
       · exact natDegree_mul_le.trans (by simp)
      omega
lemma pure_mk (V:K)(a:J K):pureRead (of (cubic V)) (root (cubic V)) a=mk (cubic V) (jpoly a):=by
 unfold pureRead jpoly
 simp only [map_add,map_mul,mk_X,mk_C]
theorem universal_pure_zero [Nontrivial K](V:K)(a:J K)
 (h:pureRead (of (cubic V)) (root (cubic V)) a=0):PureZero a:=by
 rw [pure_mk] at h
 have hh:jpoly a=0:=by
  by_contra h0
  exact mk_ne_zero_of_natDegree_lt (monic_X_pow_sub_C V (by decide:3≠0)) h0 (by
   have hd:(cubic V).natDegree=3:=natDegree_X_pow_sub_C
   change (jpoly a).natDegree < (cubic V).natDegree
   rw [hd]
   have:=jpoly_degree a
   omega) h
 have h0:=congrArg (fun f:K[X]=>f.coeff 0) hh
 have h1:=congrArg (fun f:K[X]=>f.coeff 1) hh
 have h2:=congrArg (fun f:K[X]=>f.coeff 2) hh
 exact ⟨by simpa [jpoly,coeff_X_mul] using h0,by simpa [jpoly,coeff_X_mul] using h1,by simpa [jpoly,coeff_X_mul] using h2⟩
#print axioms readA_raw
#print axioms readB_raw
#print axioms universal_pure_zero
end AtlasD6GammaPure
