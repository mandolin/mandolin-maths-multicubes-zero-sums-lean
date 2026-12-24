import D6SourceSevenFacesSeed
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def faceD4 (U V:R):R:= -U^3-V^3
def faceM (U V t h:R):R:=t*t+U*V*h*h
def faceG (U V a b e s t h:R):R×R×R×R×R×R×R:=
 let D:=faceD U V a b e s
 let L:=faceL U V (faceD4 U V) (faceM U V t h) e s
 (D,faceF0 U V a b e s L,D*a,D*e,faceG0 U V a b e s L,D*b,D*s)
lemma B_const (Y H BB T e b s h n Q:R)(hE:3*H^6+12*BB^3+16*T^2=n*Q):
 faceG 0 Y (Y*H*BB*e) b (H^3*e) s (Y^2*T*e) h=(0,0,0,0,Y^5*H^3*e^3*Q*n,0,0):=by
 simp only [faceG,faceD,faceD4,faceM,faceL,faceF0,faceG0,faceP,Prod.mk.injEq]
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | (ring; done) | linear_combination (Y^5*H^3*e^3)*hE
lemma V_const (Y H BB T e a s h n Q:R)(hE:3*H^6+12*BB^3+16*T^2=n*Q):
 faceG Y 0 a (Y*H*BB*e) s (H^3*e) (Y^2*T*e) h=(0,-Y^5*H^3*e^3*Q*n,0,0,0,0,0):=by
 simp only [faceG,faceD,faceD4,faceM,faceL,faceF0,faceG0,faceP,Prod.mk.injEq]
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | (ring; done) | linear_combination (-Y^5*H^3*e^3)*hE
lemma faceG_weighted (U V a b e s t h l:R):
 faceG (l*U) (l*V) (l^2*a) (l^2*b) (l*e) (l*s) (l^3*t) (l^2*h)=
 let v:=faceG U V a b e s t h
 (l^5*v.1,l^8*v.2.1,l^7*v.2.2.1,l^6*v.2.2.2.1,l^8*v.2.2.2.2.1,l^7*v.2.2.2.2.2.1,l^6*v.2.2.2.2.2.2):=by
 simp only [faceG,faceD,faceD4,faceM,faceL,faceF0,faceG0,faceP,Prod.mk.injEq]
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> ring
lemma D_const_L (U V X Y k e s:R)
 (hf:U^3+V^3+3*(U*X*X+V*Y*Y)+4*k^3=0):
 faceL U V (faceD4 U V) (faceM U V (3*(V*e*Y-U*s*X)) (3*(e*X+s*Y))) (4*e) (4*s)
 = -12*k^3*(V*(4*e)*(4*e)+U*(4*s)*(4*s)):=by
 unfold faceL faceD4 faceM
 linear_combination 48*(V*e*e+U*s*s)*hf
lemma D_const (U V X Y k e s:R)
 (hf:U^3+V^3+3*(U*X*X+V*Y*Y)+4*k^3=0):
 faceG U V (4*k*e) (4*k*s) (4*e) (4*s) (3*(V*e*Y-U*s*X)) (3*(e*X+s*Y))=(0,0,0,0,0,0,0):=by
 have hL:=D_const_L U V X Y k e s hf
 unfold faceG
 dsimp only
 rw [hL]
 simp only [faceD,faceF0,faceG0,faceP,Prod.mk.injEq]
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> ring
#print axioms B_const
#print axioms V_const
#print axioms faceG_weighted
#print axioms D_const
end AtlasD6SevenActual

