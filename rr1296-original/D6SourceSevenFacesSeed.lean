import D6SourceSevenSeedCore
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def faceD (U V a b e s:R):R:=24*U*V*(e*b-s*a)
def faceP (U V a b:R):R:=V*a*a+U*b*b
def faceL (U V d m e s:R):R:=16*m-3*d*(V*e*e+U*s*s)
def faceF0 (U V a b e s L:R):R:=U*(-12*faceP U V a b*b-s*L)
def faceG0 (U V a b e s L:R):R:=V*(e*L+12*a*faceP U V a b)
theorem face_norm_primitive (U V a b e s d L:R):
 let D:=faceD U V a b e s
 let A:=faceF0 U V a b e s L
 let X:=faceG0 U V a b e s L
 let r:=seedR U V d A (D*a) (D*e) X (D*b) (D*s)
 let i:=seedI U V d A (D*a) (D*e) X (D*b) (D*s)
 let J:=seedJ U V d A (D*a) (D*e) X (D*b) (D*s)
 27*(U*i*i+V*r*r-4*J^3)=d*D^6*(L+3*d*(V*e*e+U*s*s))^3:=by
 dsimp only
 unfold faceD faceF0 faceG0 faceP seedR seedI seedJ N psi
 ring
theorem face_norm (U V a b e s d t h:R):
 let D:=faceD U V a b e s
 let m:=t*t+U*V*h*h
 let L:=faceL U V d m e s
 let A:=faceF0 U V a b e s L
 let X:=faceG0 U V a b e s L
 let r:=seedR U V d A (D*a) (D*e) X (D*b) (D*s)
 let i:=seedI U V d A (D*a) (D*e) X (D*b) (D*s)
 let J:=seedJ U V d A (D*a) (D*e) X (D*b) (D*s)
 27*(U*i*i+V*r*r-4*J^3)=4096*d*D^6*m^3:=by
 dsimp only
 rw [face_norm_primitive]
 unfold faceL
 ring
def faceSeed (U V a b e s t h:R):Fin 5→R:=
 let D:=faceD U V a b e s
 let m:=t*t+U*V*h*h
 let d:= -U^3-V^3
 let L:=faceL U V d m e s
 let A:=faceF0 U V a b e s L
 let X:=faceG0 U V a b e s L
 coreSeed U V t h D m (seedR U V d A (D*a) (D*e) X (D*b) (D*s)) (seedI U V d A (D*a) (D*e) X (D*b) (D*s)) (seedJ U V d A (D*a) (D*e) X (D*b) (D*s))
theorem faceSeed_valid (U V a b e s t h:R):cube (faceSeed U V a b e s t h)=0:=by
 unfold faceSeed
 dsimp only
 apply coreSeed_valid (d:= -U^3-V^3)
 · ring
 · exact face_norm U V a b e s (-U^3-V^3) t h
#print axioms face_norm_primitive
#print axioms faceSeed_valid
end AtlasD6SevenActual
