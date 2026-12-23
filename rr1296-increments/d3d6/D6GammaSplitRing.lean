import D6GammaSplitAllField
namespace AtlasD6GammaSplitRing
open AtlasD6GammaRawFirst AtlasD6GammaExpression
variable {K L:Type*}[CommRing K][CommRing L]
def W (H0:K):K:=2*H0^2
def zz (H0 x j:K):K:= -W H0+j*j*(W H0+x)
def xx (H0 x j:K):K:=2*W H0-j*j*(W H0+2*x)
def yy (H0 x j:K):K:=W H0-2*j*j*x
def hp (H0 x j:K):K:=yy H0 x j+j*xx H0 x j
def hm (H0 x j:K):K:=yy H0 x j-j*xx H0 x j
def AA (H0 x j b c:K):K:=hp H0 x j*c*W H0-(zz H0 x j)^2-b*zz H0 x j*W H0
def DD (H0 x j b c:K):K:=3*hm H0 x j+4*(zz H0 x j-b*W H0)*c
def PP (H0 x j b c:K):K:= -4*c*(2*(zz H0 x j)^2+b*zz H0 x j*W H0-hp H0 x j*c*W H0)-3*hm H0 x j*(zz H0 x j+b*W H0)
def II (s H0 x j b c:K):K:=((s*j)^6-H0^6)*8*DD H0 x j b c-4*AA H0 x j b c*b*W H0*DD H0 x j b c+4*PP H0 x j b c*(AA H0 x j b c-b*b*(W H0)^2)
def HB (s H0 x j b c:K):K:=8*s*j*W H0*W H0*(DD H0 x j b c)^2
def rawSource (s H0 x j b c:K):Fin 7→K:=
 let H:=HB s H0 x j b c
 let D:=DD H0 x j b c
 let P:=PP H0 x j b c
 let I:=II s H0 x j b c
 ![H0*H,-H*H*s*s*j*j,
   H0^2*H*4*s*j*W H0*D*(b*W H0*D+P),
   H0^2*4*W H0*D*(b*W H0*D-P),
   H0^3*H*H*s*j*(-W H0*D^3-3*I),
   H0^3*H*(-W H0*D^3+3*I),H*s]
theorem sourceRing_map (φ:K→+*L)(s H0 x j b c:K):
 (fun i=>φ (rawSource s H0 x j b c i))=rawSource (φ s) (φ H0) (φ x) (φ j) (φ b) (φ c):=by
 funext i;fin_cases i <;> simp [rawSource,II,HB,DD,PP,AA,hp,hm,yy,xx,zz,W,map_ofNat]
theorem sourceRing_field {F:Type*}[Field F][CharZero F](s H0 x j b c:F):
 rawSource s H0 x j b c=AtlasD6GammaSplitSource.rawSource s H0 x j b c:=rfl
def out (s H0 x j b c:K)(i:Fin 5):K:=AtlasD6GammaExpression.eval (rawSource s H0 x j b c) (rawExpr i)
lemma map_expr (φ:K→+*L)(x:Fin 7→K)(e:Expr):
 φ (AtlasD6GammaExpression.eval x e)=AtlasD6GammaExpression.eval (fun i=>φ (x i)) e:=by
 induction e <;> simp_all [AtlasD6GammaExpression.eval]
theorem out_map (φ:K→+*L)(s H0 x j b c:K)(i:Fin 5):
 φ (out s H0 x j b c i)=out (φ s) (φ H0) (φ x) (φ j) (φ b) (φ c) i:=by
 unfold out
 rw [map_expr,sourceRing_map]
theorem out_field {F:Type*}[Field F][CharZero F](s H0 x j b c:F)(hx:x^3=2*(s^6-H0^6))(i:Fin 5):
 out s H0 x j b c i=0:=by
 have h:=AtlasD6GammaSplitAllField.actual_split_all_field s H0 x j b c hx
 rw [← sourceRing_field] at h
 have hh:=congrFun (rawExpr_eval (rawSource s H0 x j b c)) i
 exact hh.trans (congrFun h i)
#print axioms out_map
#print axioms out_field
end AtlasD6GammaSplitRing