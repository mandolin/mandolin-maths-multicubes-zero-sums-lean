import D6SourceSevenSplitActualNorms
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
theorem splitActualSeed_core (c V X Y B ell r:R):
 let d:=splitActualD4 c V
 let J:=splitJ0 d ell
 let G:=splitG0 c V X Y
 let D:=splitActualFaceD c V X Y B ell r
 faceSeedRow (splitActualRow c V X Y B ell r)=
 coreSeed (-c^2*V) V (splitCoreT c V J G r) (splitCoreH V J G r) D (splitCoreM c V J G r)
 (splitActualNR c V X Y B ell r) (splitActualNI c V X Y B ell r) (splitActualNJ c V X Y B ell r):=by
 dsimp only
 unfold splitCoreM
 rw [←splitRow_m c V (splitJ0 (splitActualD4 c V) ell) (splitG0 c V X Y) (splitR0 (splitActualD4 c V) ell V B) (splitT0 (splitActualD4 c V) ell V B) ell r]
 rfl
theorem splitCore_vector (c V J G r D R0 I0 J0 x y z w B:R)
 (hU:-c^2*V=x+z)(hV:V=y+w)
 (hx:splitCoreX c V J G r R0 I0=splitCoreB c V J G r D*(x-z))
 (hy:splitCoreY c V J G r R0 I0=splitCoreB c V J G r D*(y-w))
 (hz:splitCoreZ c V J G r D J0=2*splitCoreB c V J G r D*B):
 coreSeed (-c^2*V) V (splitCoreT c V J G r) (splitCoreH V J G r) D (splitCoreM c V J G r) R0 I0 J0=
 fun i=>2*splitCoreB c V J G r D*(![x,y,z,w,B]:Fin 5→R) i:=by
 have hvec:coreSeed (-c^2*V) V (splitCoreT c V J G r) (splitCoreH V J G r) D (splitCoreM c V J G r) R0 I0 J0=
 ![splitCoreB c V J G r D*(-c^2*V)+splitCoreX c V J G r R0 I0,
 splitCoreB c V J G r D*V+splitCoreY c V J G r R0 I0,
 splitCoreB c V J G r D*(-c^2*V)-splitCoreX c V J G r R0 I0,
 splitCoreB c V J G r D*V-splitCoreY c V J G r R0 I0,
 splitCoreZ c V J G r D J0]:=by
   funext i
   fin_cases i <;> simp [coreSeed,splitCoreB,splitCoreX,splitCoreY,splitCoreZ] <;> ring
 rw [hvec,hx,hy,hz]
 -- avoid rewriting V inside the core factor
 let BB:=splitCoreB c V J G r D
 change ![BB*(-c^2*V)+BB*(x-z),BB*V+BB*(y-w),BB*(-c^2*V)-BB*(x-z),BB*V-BB*(y-w),2*BB*B]=_
 have h1:BB*(-c^2*V)=BB*(x+z):=congrArg (BB*·) hU
 have h2:BB*V=BB*(y+w):=congrArg (BB*·) hV
 rw [h1,h2]
 funext i
 fin_cases i <;> simp <;> ring
theorem splitShape_from_cube (c V x y z w B:R)(hU:-c^2*V=x+z)(hV:V=y+w)
 (hc:cube (![x,y,z,w,B]:Fin 5→R)=0):
 3*(-c^2*V)*(x-z)^2+3*V*(y-w)^2+4*B^3=splitActualD4 c V:=by
 unfold splitActualD4
 rw [hU,hV]
 unfold cube at hc
 simp [Fin.sum_univ_succ] at hc
 linear_combination 4*hc
variable [IsDomain R][CharZero R]
theorem splitActualSeed_proportional (c x y z w B ell r:R)
 (hU:x+z= -c^2*(y+w))(hc:c≠0)(hV:y+w≠0)
 (hG:splitG0 c (y+w) (x-z) (y-w)≠0)
 (hC:cube (![x,y,z,w,B]:Fin 5→R)=0):
 let V:=y+w
 let X:=x-z
 let Y:=y-w
 let J:=splitJ0 (splitActualD4 c V) ell
 let G:=splitG0 c V X Y
 let D:=splitActualFaceD c V X Y B ell r
 faceSeedRow (splitActualRow c V X Y B ell r)=
 fun i=>2*splitCoreB c V J G r D*(![x,y,z,w,B]:Fin 5→R) i:=by
 dsimp only
 let V:=y+w
 let X:=x-z
 let Y:=y-w
 let d:=splitActualD4 c V
 let J:=splitJ0 d ell
 let G:=splitG0 c V X Y
 let D:=splitActualFaceD c V X Y B ell r
 let nr:=splitActualNR c V X Y B ell r
 let ni:=splitActualNI c V X Y B ell r
 let nj:=splitActualNJ c V X Y B ell r
 have hs:3*(-c^2*V)*X^2+3*V*Y^2+4*B^3=d:=splitShape_from_cube c V x y z w B hU.symm rfl hC
 have hp:=splitCore_plus c V J G r D nr ni X Y hV rfl (splitActual_normplus c V X Y B ell r)
 have hm:=splitCore_minus c V J G r D nr ni X Y B d hV hG rfl hs (splitActual_normminus c V X Y B ell r)
 have hXY:=splitCore_XY c V J G r D nr ni X Y hc hV hp hm
 have hz:=splitCore_Z c V J G r D nj B hV (splitActual_Jseed c V X Y B ell r)
 rw [splitActualSeed_core]
 exact splitCore_vector c V J G r D nr ni nj x y z w B hU.symm rfl hXY.1 hXY.2 hz
#print axioms splitActualSeed_core
#print axioms splitCore_vector
#print axioms splitShape_from_cube
#print axioms splitActualSeed_proportional
end AtlasD6SevenActual

