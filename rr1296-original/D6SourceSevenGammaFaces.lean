import D6SourceSevenGammaNorm
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def gammaAB (j α A B E:R):R := j*(A+α*(E-B))
def gammaBA (V α A B E:R):R := V*(A-α*(E+B))
theorem gamma_face_pm (U V j α A B E:R)(h:U*V= -j^2):
 let a:=gammaAB j α A B E
 let b:=gammaBA V α A B E
 let e:=j*(B+E)
 let s:=V*(B-E)
 let D:=faceD U V a b e s
 let L:=faceL U V (4*α^3) 0 e s
 let f0:=faceF0 U V a b e s L
 let g0:=faceG0 U V a b e s L
 (V*f0+j*g0=-2*D*V*j*α*A)∧
 (V*f0-j*g0=2*D*V*j*α^2*E):=by
 dsimp only
 unfold faceF0 faceG0 faceL
 have hp:faceP U V (gammaAB j α A B E) (gammaBA V α A B E)=4*V*j^2*α*E*(A-α*B):=by
   unfold faceP gammaAB gammaBA
   linear_combination V*(A-α*(E+B))^2*h
 rw [hp]
 have hq:V*(j*(B+E))*(j*(B+E))+U*(V*(B-E))*(V*(B-E))=4*V*j^2*B*E:=by
   linear_combination V*(B-E)^2*h
 rw [hq]
 have hd:faceD U V (gammaAB j α A B E) (gammaBA V α A B E) (j*(B+E)) (V*(B-E))=
 -48*V*j^3*E*(A-2*α*B):=by
   unfold faceD gammaAB gammaBA
   linear_combination 48*j*V*E*(A-2*α*B)*h
 rw [hd]
 unfold gammaAB gammaBA
 constructor
 · linear_combination (-48*V^2*j^2*α*E*(A-α*B)*(A-α*(E+B)) +48*V^2*j^2*α^3*B*E*(B-E))*h
 · linear_combination (-48*V^2*j^2*α*E*(A-α*B)*(A-α*(E+B)) +48*V^2*j^2*α^3*B*E*(B-E))*h
#print axioms gamma_face_pm
end AtlasD6SevenActual

