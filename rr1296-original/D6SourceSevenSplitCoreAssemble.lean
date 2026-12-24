import D6SourceSevenFacesSeed
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R][IsDomain R][CharZero R]
def splitCoreM (c V J G r:R):R:=4*V^2*(c*V)^2*J^2*G^2*r^2
def splitCoreC (c V G r D:R):R:=2*V*(c*V)*G*r*D
def splitCoreT (c V J G r:R):R:=-V*(c*V)*(J*J+G*G)*r
def splitCoreH (V J G r:R):R:=-V*(J*J-G*G)*r
def splitCoreB (c V J G r D:R):R:=64*D^3*(splitCoreM c V J G r)^2
def splitCoreX (c V J G r R0 I0:R):R:=-3*(I0*splitCoreT c V J G r-V*R0*splitCoreH V J G r)
def splitCoreY (c V J G r R0 I0:R):R:=-3*(R0*splitCoreT c V J G r+(-c^2*V)*I0*splitCoreH V J G r)
def splitCoreZ (c V J G r D J0:R):R:=-24*D*splitCoreM c V J G r*J0
theorem splitCore_plus (c V J G r D R0 I0 X Y:R)
 (hv:V≠0)(hG:G=64*V*(V*Y+c*V*X))
 (hn:3*(V^2*R0+V*(c*V)*I0)= (splitCoreC c V G r D)^3*J^4):
 V*splitCoreY c V J G r R0 I0+c*V*splitCoreX c V J G r R0 I0=
 splitCoreB c V J G r D*(V*Y+c*V*X):=by
 let C:=splitCoreC c V G r D
 let BB:=splitCoreB c V J G r D
 let xp:=splitCoreX c V J G r R0 I0
 let yp:=splitCoreY c V J G r R0 I0
 have hp:V*(V*yp+c*V*xp)=2*V*(c*V)*G^2*r*(3*(V^2*R0+V*(c*V)*I0)):=by
   dsimp [xp,yp,splitCoreX,splitCoreY,splitCoreT,splitCoreH]
   ring
 rw [hn] at hp
 have hp2:64*(2*V*(c*V)*G^2*r*(C^3*J^4))=BB*G:=by
   dsimp [C,BB,splitCoreC,splitCoreB,splitCoreM]
   ring
 have he:(64*V)*((V*yp+c*V*xp)-BB*(V*Y+c*V*X))=0:=by
   change 64 * (2 * V * (c * V) * G ^ 2 * r * (C ^ 3 * J ^ 4)) = BB * G at hp2
   change V * (V * yp + c * V * xp) = 2 * V * (c * V) * G ^ 2 * r * (C ^ 3 * J ^ 4) at hp
   linear_combination 64*hp+hp2+BB*hG
 exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hv))
theorem splitCore_minus (c V J G r D R0 I0 X Y B d:R)
 (hv:V≠0)(hg:G≠0)(hG:G=64*V*(V*Y+c*V*X))
 (hshape:3*(-c^2*V)*X^2+3*V*Y^2+4*B^3=d)
 (hn:9*(V^2*R0-V*(c*V)*I0)= (splitCoreC c V G r D)^3*(16*V)^3*(d-4*B^3)*J^2):
 V*splitCoreY c V J G r R0 I0-c*V*splitCoreX c V J G r R0 I0=
 splitCoreB c V J G r D*(V*Y-c*V*X):=by
 let C:=splitCoreC c V G r D
 let BB:=splitCoreB c V J G r D
 let xp:=splitCoreX c V J G r R0 I0
 let yp:=splitCoreY c V J G r R0 I0
 have hm:3*V*(V*yp-c*V*xp)=2*V*(c*V)*J^2*r*(9*(V^2*R0-V*(c*V)*I0)):=by
   dsimp [xp,yp,splitCoreX,splitCoreY,splitCoreT,splitCoreH]
   ring
 rw [hn] at hm
 have hm2:G*(2*V*(c*V)*J^2*r*(C^3*(16*V)^3*(d-4*B^3)*J^2))=64*V^3*BB*(d-4*B^3):=by
   dsimp [C,BB,splitCoreC,splitCoreB,splitCoreM]
   ring
 have hs:3*G*(V*Y-c*V*X)=64*V^2*(d-4*B^3):=by
   rw [hG]
   linear_combination (64*V^2)*hshape
 have he:(3*V*G)*((V*yp-c*V*xp)-BB*(V*Y-c*V*X))=0:=by
   change 3*V*(V*yp-c*V*xp)=2*V*(c*V)*J^2*r*(C^3*(16*V)^3*(d-4*B^3)*J^2) at hm
   linear_combination G*hm+hm2-V*BB*hs
 exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hv) hg))
theorem splitCore_XY (c V J G r D R0 I0 X Y:R)
 (hc:c≠0)(hv:V≠0)
 (hp:V*splitCoreY c V J G r R0 I0+c*V*splitCoreX c V J G r R0 I0=splitCoreB c V J G r D*(V*Y+c*V*X))
 (hm:V*splitCoreY c V J G r R0 I0-c*V*splitCoreX c V J G r R0 I0=splitCoreB c V J G r D*(V*Y-c*V*X)):
 splitCoreX c V J G r R0 I0=splitCoreB c V J G r D*X ∧
 splitCoreY c V J G r R0 I0=splitCoreB c V J G r D*Y:=by
 have hx:(2*c*V)*(splitCoreX c V J G r R0 I0-splitCoreB c V J G r D*X)=0:=by linear_combination hp-hm
 have hy:(2*V)*(splitCoreY c V J G r R0 I0-splitCoreB c V J G r D*Y)=0:=by linear_combination hp+hm
 exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hc) hv)),
 sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (mul_ne_zero (by norm_num) hv))⟩
theorem splitCore_Z (c V J G r D J0 B:R)(hv:V≠0)
 (hj:3*V*J0= -16*V*B*(splitCoreC c V G r D)^2*J^2):
 splitCoreZ c V J G r D J0=2*splitCoreB c V J G r D*B:=by
 have he:V*(3*J0+16*B*(splitCoreC c V G r D)^2*J^2)=0:=by linear_combination hj
 have h:3*J0= -16*B*(splitCoreC c V G r D)^2*J^2:=by
   simpa only [neg_mul] using eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp he).resolve_left hv)
 calc
  splitCoreZ c V J G r D J0= -8*D*splitCoreM c V J G r*(3*J0):=by unfold splitCoreZ;ring
  _=2*splitCoreB c V J G r D*B:=by rw [h];unfold splitCoreB splitCoreM splitCoreC;ring
#print axioms splitCore_plus
#print axioms splitCore_minus
#print axioms splitCore_XY
#print axioms splitCore_Z
end AtlasD6SevenActual

