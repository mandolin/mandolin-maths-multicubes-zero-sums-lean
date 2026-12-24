import D6SourceSevenUnit2Stability
import D6SourceSevenUnit2RawNormalize
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def unit2RawNf (S V0 D w B0 A L t h δ:R):Fin 7→R:=
 let row:=unit2Raw S V0 D w B0 A L t h
 let nfD:=unit2D16 S V0 D w B0 A
 let nfL:=unit2L16 S V0 D w A L (δ*D^3) (rowM row)
 ![nfD,-row 0*row 5*nfL,nfD*row 2,nfD*row 4,row 1*row 4*nfL,nfD*row 3,nfD*row 5]
theorem unit2Raw_d4_actual (S V0 D w B0 A L t h δ:R)(hd:S^6*V0^3-V0^3=8*δ):
 rowD4 (unit2Raw S V0 D w B0 A L t h)=8*(δ*D^3):=by
 change -(-S*S*V0*D)^3-(V0*D)^3=8*(δ*D^3)
 exact unit2Raw_d4 S V0 D δ hd
theorem unit2Raw_m_actual (S V0 D w B0 A L t h:R):
 rowM (unit2Raw S V0 D w B0 A L t h)=t*t+(-S*S*V0*D)*(V0*D)*h*h:=rfl
theorem unit2Raw_faces_actual (S V0 D w B0 A L t h δ:R)(hd:S^6*V0^3-V0^3=8*δ)(j:Fin 7):
 rowFaces (unit2Raw S V0 D w B0 A L t h) j=16*unit2RawNf S V0 D w B0 A L t h δ j:=by
 let row:=unit2Raw S V0 D w B0 A L t h
 let nfD:=unit2D16 S V0 D w B0 A
 let nfL:=unit2L16 S V0 D w A L (δ*D^3) (rowM row)
 change rowFaces row j=16*(![nfD,-row 0*row 5*nfL,nfD*row 2,nfD*row 4,row 1*row 4*nfL,nfD*row 3,nfD*row 5]:Fin 7→R) j
 have hD:faceD (row 0) (row 1) (row 2) (row 3) (row 4) (row 5)=16*nfD:=unit2Raw_D16 S V0 D w B0 A L t h
 have hP:faceP (row 0) (row 1) (row 2) (row 3)=0:=unit2Raw_faceP S V0 D w B0 A L t h
 have hL:faceL (row 0) (row 1) (rowD4 row) (rowM row) (row 4) (row 5)=16*nfL:=by
   rw [show rowD4 row=8*(δ*D^3) from unit2Raw_d4_actual S V0 D w B0 A L t h δ hd]
   exact unit2Raw_L16 S V0 D w B0 A L t h (δ*D^3)
 unfold rowFaces faceArray
 change (![faceD (row 0) (row 1) (row 2) (row 3) (row 4) (row 5),
 faceF0 (row 0) (row 1) (row 2) (row 3) (row 4) (row 5) (faceL (row 0) (row 1) (rowD4 row) (rowM row) (row 4) (row 5)),
 faceD (row 0) (row 1) (row 2) (row 3) (row 4) (row 5)*row 2,
 faceD (row 0) (row 1) (row 2) (row 3) (row 4) (row 5)*row 4,
 faceG0 (row 0) (row 1) (row 2) (row 3) (row 4) (row 5) (faceL (row 0) (row 1) (rowD4 row) (rowM row) (row 4) (row 5)),
 faceD (row 0) (row 1) (row 2) (row 3) (row 4) (row 5)*row 3,
 faceD (row 0) (row 1) (row 2) (row 3) (row 4) (row 5)*row 5]:Fin 7→R) j=_
 rw [hD,hL]
 unfold faceF0 faceG0
 rw [hP]
 fin_cases j <;> simp <;> ring
#print axioms unit2Raw_d4_actual
#print axioms unit2Raw_faces_actual
end AtlasD6SevenActual

