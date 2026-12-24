import D6SourceSevenUnit2Normalized
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def unit2Raw (S V0 D w B0 A L t h:R):Fin 8→R:=
 let j:=S*V0
 ![-S*S*V0*D,V0*D,-w*B0*j*D,w*B0*V0*D,w*(A+L)*j,w*(A-L)*V0,t,h]
def unit2D16 (S V0 D w B0 A:R):R:=-3*(S*V0)^3*D^3*w*w*B0*V0*A
def unit2L16 (S V0 D w A L δ m:R):R:=m-6*δ*V0*D*w*w*(S*V0)^2*A*L
theorem unit2Raw_faceP (S V0 D w B0 A L t h:R):
 let row:=unit2Raw S V0 D w B0 A L t h
 faceP (row 0) (row 1) (row 2) (row 3)=0:=by
 simp [unit2Raw,faceP]
 ring
theorem unit2Raw_D16 (S V0 D w B0 A L t h:R):
 let row:=unit2Raw S V0 D w B0 A L t h
 faceD (row 0) (row 1) (row 2) (row 3) (row 4) (row 5)=16*unit2D16 S V0 D w B0 A:=by
 simp [unit2Raw,faceD,unit2D16]
 ring
theorem unit2Raw_L16 (S V0 D w B0 A L t h δ:R):
 let row:=unit2Raw S V0 D w B0 A L t h
 let m:=t*t+row 0*row 1*h*h
 faceL (row 0) (row 1) (8*δ) m (row 4) (row 5)=16*unit2L16 S V0 D w A L δ m:=by
 simp [unit2Raw,faceL,unit2L16]
 ring
theorem unit2Raw_d4 (S V0 D δ:R)(hd:S^6*V0^3-V0^3=8*δ):
 -(-S*S*V0*D)^3-(V0*D)^3=8*(δ*D^3):=by
 linear_combination D^3*hd
theorem unit2Raw_normalized_seed (S V0 D w B0 A L t h δ:R)(hd:S^6*V0^3-V0^3=8*δ):
 let row:=unit2Raw S V0 D w B0 A L t h
 let U:=row 0
 let V:=row 1
 let a:=row 2
 let b:=row 3
 let e:=row 4
 let s:=row 5
 let m:=t*t+U*V*h*h
 let DD:=unit2D16 S V0 D w B0 A
 let LL:=unit2L16 S V0 D w A L (δ*D^3) m
 faceSeed U V a b e s t h=fun j=>16^4*seed2small U V t h DD m (δ*D^3) (-U*s*LL) (DD*a) (DD*e) (V*e*LL) (DD*b) (DD*s) j:=by
 dsimp only
 unfold faceSeed
 dsimp only
 have hD:=unit2Raw_D16 S V0 D w B0 A L t h
 have hP:=unit2Raw_faceP S V0 D w B0 A L t h
 have hL:=unit2Raw_L16 S V0 D w B0 A L t h (δ*D^3)
 have hd4:-(unit2Raw S V0 D w B0 A L t h 0)^3-(unit2Raw S V0 D w B0 A L t h 1)^3=8*(δ*D^3):=by
   change -(-S*S*V0*D)^3-(V0*D)^3=8*(δ*D^3)
   exact unit2Raw_d4 S V0 D δ hd
 dsimp only at hD hP hL
 rw [hd4,hD]
 -- rewrite t/h projections only, leaving the others unexpanded
 have ht:unit2Raw S V0 D w B0 A L t h 6=t:=rfl
 have hh:unit2Raw S V0 D w B0 A L t h 7=h:=rfl
 rw [hL]
 unfold faceF0 faceG0
 rw [hP]
 simp only [mul_zero,zero_mul,zero_sub,add_zero,zero_add]
 -- expose every common 16 factor
 generalize unit2Raw S V0 D w B0 A L t h 0=U at *
 generalize unit2Raw S V0 D w B0 A L t h 1=V at *
 generalize unit2Raw S V0 D w B0 A L t h 2=a at *
 generalize unit2Raw S V0 D w B0 A L t h 3=b at *
 generalize unit2Raw S V0 D w B0 A L t h 4=e at *
 generalize unit2Raw S V0 D w B0 A L t h 5=s at *
 let m:=t*t+U*V*h*h
 generalize unit2D16 S V0 D w B0 A=DD at *
 generalize unit2L16 S V0 D w A L (δ*D^3) m=LL at *
 have h1:U * -(s*(16*LL))=16*(-U*s*LL):=by ring
 have h2:V*(e*(16*LL))=16*(V*e*LL):=by ring
 rw [h1,h2]
 simp only [mul_assoc]
 simpa only [m,mul_assoc,neg_mul] using seed2_factor16 U V t h DD m (δ*D^3) (-U*s*LL) (DD*a) (DD*e) (V*e*LL) (DD*b) (DD*s)
#print axioms unit2Raw_D16
#print axioms unit2Raw_L16
#print axioms unit2Raw_normalized_seed
end AtlasD6SevenActual

