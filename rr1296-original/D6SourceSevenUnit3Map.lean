import D6SourceSevenUnit3Closure
import D6SourceSevenGauss
set_option linter.all false
namespace AtlasD6SevenActual
open MvPolynomial
variable {R T:Type*}[CommRing R][CommRing T]
theorem map_small3 (f:R→+*T)(U V a b e s t h m:R)(j:Fin 5):
 f (small3 U V a b e s t h m j)=small3 (f U) (f V) (f a) (f b) (f e) (f s) (f t) (f h) (f m) j:=by
 fin_cases j <;> simp [map_ofNat,small3,seed3_small,seedR,seedI,seedJ,N,psi,faceP]
theorem map_unit3row (f:R→+*T)(S V z r u D:R)(j:Fin 8):
 f (unit3row S V z r u D j)=unit3row (f S) (f V) (f z) (f r) (f u) (f D) j:=by
 fin_cases j <;> simp [map_ofNat,unit3row,unit3A,unit3W,unit3B,unit3L,unit3Z]
theorem map_m3 (f:R→+*T)(S V r u D:R):
 f (unit3M3 S V r u D)=unit3M3 (f S) (f V) (f r) (f u) (f D):=by
 simp [map_ofNat,unit3M3,unit3W,unit3A]

#print axioms map_small3
#print axioms map_unit3row
#print axioms map_m3
end AtlasD6SevenActual

