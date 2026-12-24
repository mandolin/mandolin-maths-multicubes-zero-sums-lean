import D6GammaSplitSpecialize
namespace AtlasD6GammaSplitJSource
open AtlasD6GammaLanes AtlasD6GammaExpression AtlasD6GammaPure AtlasD6GammaSplitRing
def se (s H x j b c:Expr):Fin 7→Expr:=
 let W:=Expr.scale 2 (sq H)
 let Z:= -W+j*j*(W+x)
 let X:=Expr.scale 2 W-j*j*(W+Expr.scale 2 x)
 let y:=W-Expr.scale 2 j*j*x
 let hp:=y+j*X
 let hm:=y-j*X
 let A:=hp*c*W-sq Z-b*Z*W
 let D:=Expr.scale 3 hm+Expr.scale 4 (Z-b*W)*c
 let P:= -(Expr.scale 4 c*(Expr.scale 2 (sq Z)+b*Z*W-hp*c*W))-Expr.scale 3 hm*(Z+b*W)
 let I:=(p6 (s*j)-p6 H)*Expr.scale 8 D-Expr.scale 4 A*b*W*D+Expr.scale 4 P*(A-b*b*sq W)
 let HB:=Expr.scale 8 s*j*W*W*D*D
 ![H*HB,-HB*HB*s*s*j*j,sq H*HB*Expr.scale 4 s*j*W*D*(b*W*D+P),
 sq H*Expr.scale 4 W*D*(b*W*D-P),cb H*HB*HB*s*j*(-W*cb D-Expr.scale 3 I),
 cb H*HB*(-W*cb D+Expr.scale 3 I),HB*s]
variable {K L:Type*}[CommRing K][CommRing L]
def jpow (ctx:Ctx K)(a:J K):Nat→J K
 | 0=>a
 | n+1=>jmul ctx (jpow ctx a n) a
def jeval (ctx:Ctx K)(x:Fin 7→J K):Expr→J K
 | .var i=>x i
 | .zero=>jzero
 | .plus a b=>jadd (jeval ctx x a) (jeval ctx x b)
 | .neg a=>jneg (jeval ctx x a)
 | .times a b=>jmul ctx (jeval ctx x a) (jeval ctx x b)
 | .scale k a=>jscale (k:K) (jeval ctx x a)
 | .power n a=>jpow ctx (jeval ctx x a) n
lemma jpow_read (φ:K→+*L)(u:L)(ctx:Ctx K)(a:J K)(h:u^3=φ ctx.V)(n:Nat):
 pureRead φ u (jpow ctx a n)=(pureRead φ u a)^(n+1):=by
 induction n with
 | zero=>simp [jpow]
 | succ n ih=>rw [jpow,pureMul _ _ _ _ _ h,ih];exact (pow_succ _ (n+1)).symm
lemma jeval_read (φ:K→+*L)(u:L)(ctx:Ctx K)(x:Fin 7→J K)(h:u^3=φ ctx.V)(e:Expr):
 pureRead φ u (jeval ctx x e)=AtlasD6GammaExpression.eval (fun i=>pureRead φ u (x i)) e:=by
 induction e with
 | var i=>rfl
 | zero=>exact pureZero _ _
 | plus a b ia ib=>simp only [jeval,AtlasD6GammaExpression.eval,pureAdd,ia,ib]
 | neg a ia=>simp only [jeval,AtlasD6GammaExpression.eval,pureNeg,ia]
 | times a b ia ib=>simp only [jeval,AtlasD6GammaExpression.eval,pureMul _ _ _ _ _ h,ia,ib]
 | scale k a ia=>simp only [jeval,AtlasD6GammaExpression.eval,pureScale,map_intCast,ia]
 | power n a ia=>simp only [jeval,AtlasD6GammaExpression.eval,jpow_read _ _ _ _ h,ia]
def jc (s:K):J K:=⟨s,0,0,0⟩
def jx:J K:=⟨0,1,0,0⟩
def splitJ (ctx:Ctx K)(s H j b c:K)(i:Fin 7):J K:=
 jeval ctx ![jc s,jc H,jx,jc j,jc b,jc c,jzero] (se (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) i)
set_option maxHeartbeats 8000000 in
lemma se_eval (s H x j b c:K)(i:Fin 7):
 AtlasD6GammaExpression.eval ![s,H,x,j,b,c,0] (se (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) i)=rawSource s H x j b c i:=by
 fin_cases i <;> simp [se,rawSource,HB,II,PP,DD,AA,hp,hm,yy,xx,zz,AtlasD6GammaSplitRing.W,AtlasD6GammaExpression.eval,ev_add,ev_sub,ev_mul,ev_neg,ev_scale,ev_sq,ev_cb,ev_p6,mul_assoc,pow_two,neg_mul, sub_eq_add_neg] <;> ring
lemma splitJ_read (φ:K→+*L)(u:L)(ctx:Ctx K)(s H j b c:K)(h:u^3=φ ctx.V)(i:Fin 7):
 pureRead φ u (splitJ ctx s H j b c i)=rawSource (φ s) (φ H) u (φ j) (φ b) (φ c) i:=by
 unfold splitJ
 rw [jeval_read _ _ _ _ h]
 have hh:(fun i=>pureRead φ u (![jc s,jc H,jx,jc j,jc b,jc c,jzero] i))=![φ s,φ H,u,φ j,φ b,φ c,0]:=by
  funext i;fin_cases i <;> simp [jc,jx,jzero,pureRead]
 rw [hh,se_eval]
#print axioms splitJ_read
end AtlasD6GammaSplitJSource