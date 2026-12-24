import D6SourceSevenFacesSeed
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
lemma gammaNormPlus (U V j d a b e x y z:R):
 N d (V*a+j*x) (V*b+j*y) (V*e+j*z)=
 V^2*seedR U V d a b e x y z+V*j*seedI U V d a b e x y z+
 (U*V+j^2)*(V*psi d x y z a b e+j*N d x y z):=by
 unfold seedR seedI N psi
 ring
lemma gammaNormMinus (U V j d a b e x y z:R):
 N d (V*a-j*x) (V*b-j*y) (V*e-j*z)=
 V^2*seedR U V d a b e x y z-V*j*seedI U V d a b e x y z+
 (U*V+j^2)*(V*psi d x y z a b e-j*N d x y z):=by
 unfold seedR seedI N psi
 ring
lemma gammaPsiMinus (U V j d a b e x y z:R):
 psi d (V*a-j*x) (V*b-j*y) (V*e-j*z) x y z=
 V*seedI U V d a b e x y z-2*j*(V*psi d x y z a b e-j*N d x y z)+
 (U*V+j^2)*N d x y z:=by
 unfold seedI N psi
 ring
lemma gammaNormLinear (α A B K:R):N (4*α^3) (-K*α*A) (K*(A-α*B)) (K*B)=0:=by
 unfold N
 ring
lemma gammaNormRank1 (α K:R):N (4*α^3) (K*α^2) (K*α) K=0:=by unfold N;ring
lemma gammaPsiRank1 (α K a b e:R):psi (4*α^3) (K*α^2) (K*α) K a b e=0:=by unfold psi;ring
lemma gammaNormRank1_first (α K a b e δ:R):
 let d:=4*α^3
 (48*(K*α^2)^2-12*d*(K*α)*K)*a+
 (12*d*(K*α)^2-12*d*(K*α^2)*K)*b+
 (3*d^2*K^2-12*d*(K*α^2)*(K*α))*e+
 (4*(K*α)^3+2*d*K^3-12*(K*α^2)*(K*α)*K)*δ=0:=by
 dsimp only
 ring
lemma gamma_J_pm (U V j d a b e x y z:R)(h:U*V= -j^2):
 V*seedJ U V d a b e x y z =
 4*(V*a+j*x)*(V*a-j*x)+d*((V*b+j*y)*(V*e-j*z)+(V*b-j*y)*(V*e+j*z)):=by
 unfold seedJ
 linear_combination (4*x*x+2*d*y*z)*h
#print axioms gammaNormPlus
#print axioms gammaNormMinus
#print axioms gammaPsiMinus
#print axioms gammaNormRank1_first
#print axioms gamma_J_pm
end AtlasD6SevenActual

