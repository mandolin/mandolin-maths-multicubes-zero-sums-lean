import D6SourceSevenGammaFaces
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
theorem gamma_d0 (S H Z n Q v0 lam:R)
 (hg:4*Z^3-S^6+H^6=n*Q):
 -(-lam*S^2*v0)^3-(lam*H^2*v0)^3+lam^3*v0^3*Q*n=4*(lam*v0*Z)^3:=by
 linear_combination -(lam*v0)^3*hg
theorem gamma_face_pm_all (U V j α A B E:R)(huv:U*V= -j^2):
 let a:=gammaAB j α A B E
 let b:=gammaBA V α A B E
 let e:=j*(B+E)
 let s:=V*(B-E)
 let D:=faceD U V a b e s
 let L:=faceL U V (4*α^3) 0 e s
 let f0:=faceF0 U V a b e s L
 let g0:=faceG0 U V a b e s L
 let K:=2*D*V*j
 V*f0+j*g0= -K*α*A ∧ V*(D*a)+j*(D*b)=K*(A-α*B) ∧
 V*(D*e)+j*(D*s)=K*B ∧ V*f0-j*g0=(K*E)*α^2 ∧
 V*(D*a)-j*(D*b)=(K*E)*α ∧ V*(D*e)-j*(D*s)=K*E:=by
 dsimp only
 have hh:=gamma_face_pm U V j α A B E huv
 dsimp only at hh
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · convert hh.1 using 1 <;> ring
 · unfold gammaAB gammaBA;ring
 · ring
 · convert hh.2 using 1 <;> ring
 · unfold gammaAB gammaBA;ring
 · ring
#print axioms gamma_d0
#print axioms gamma_face_pm_all
end AtlasD6SevenActual
