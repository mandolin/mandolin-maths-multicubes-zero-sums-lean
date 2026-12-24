import D6SourceSevenUnit2Normalized
import D6SourceSevenNslotActual
import Mathlib.RingTheory.Ideal.Quotient.Basic
set_option linter.all false
namespace AtlasD6SevenActual
variable {R T:Type*}[CommRing R][CommRing T]
theorem map_seed2small (f:R→+*T)(U V t h D m d a b e x y z:R)(j:Fin 5):
 f (seed2small U V t h D m d a b e x y z j)=
 seed2small (f U) (f V) (f t) (f h) (f D) (f m) (f d) (f a) (f b) (f e) (f x) (f y) (f z) j:=by
 fin_cases j <;> simp [seed2small,norm16,psi16,map_ofNat]
theorem map_faceArray (f:R→+*T)(U V a b e s t h:R)(j:Fin 7):
 f (faceArray U V a b e s t h j)=faceArray (f U) (f V) (f a) (f b) (f e) (f s) (f t) (f h) j:=by
 fin_cases j <;> simp [faceArray,faceD,faceL,faceP,faceF0,faceG0,map_ofNat]
theorem seed2small_weighted (lam U V t h D m d a b e x y z:R):
 seed2small (lam*U) (lam*V) (lam^3*t) (lam^2*h) (lam^5*D) (lam^6*m) (lam^3*d)
   (lam^8*a) (lam^7*b) (lam^6*e) (lam^8*x) (lam^7*y) (lam^6*z)
 =fun j=>lam^28*seed2small U V t h D m d a b e x y z j:=by
 funext j
 fin_cases j <;> simp [seed2small,norm16,psi16] <;> ring
def unit2Weights:Fin 8→Nat:=![1,1,2,2,1,1,3,2]
def unit2FaceWeights:Fin 7→Nat:=![5,8,7,6,8,7,6]
def u2Weighted (lam:R)(row:Fin 8→R):Fin 8→R:=fun j=>lam^(unit2Weights j)*row j
def rowD4 (row:Fin 8→R):R:= -(row 0)^3-(row 1)^3
def rowM (row:Fin 8→R):R:= row 6*row 6+row 0*row 1*row 7*row 7
def rowFaces (row:Fin 8→R):Fin 7→R:=faceArray (row 0) (row 1) (row 2) (row 3) (row 4) (row 5) (row 6) (row 7)
theorem rowD4_weighted (lam:R)(row:Fin 8→R):rowD4 (u2Weighted lam row)=lam^3*rowD4 row:=by
 simp [rowD4,u2Weighted,unit2Weights]
 ring
theorem rowM_weighted (lam:R)(row:Fin 8→R):rowM (u2Weighted lam row)=lam^6*rowM row:=by
 simp [rowM,u2Weighted,unit2Weights]
 ring
theorem rowFaces_weighted (lam:R)(row:Fin 8→R)(j:Fin 7):
 rowFaces (u2Weighted lam row) j=lam^(unit2FaceWeights j)*rowFaces row j:=by
 fin_cases j <;> simp [rowFaces,u2Weighted,unit2Weights,unit2FaceWeights,faceArray,faceD,faceP,faceL,faceF0,faceG0] <;> ring
theorem map_rowD4 (f:R→+*T)(row:Fin 8→R):f (rowD4 row)=rowD4 (fun j=>f (row j)):=by simp [rowD4]
theorem map_rowM (f:R→+*T)(row:Fin 8→R):f (rowM row)=rowM (fun j=>f (row j)):=by simp [rowM]
theorem map_rowFaces (f:R→+*T)(row:Fin 8→R)(j:Fin 7):f (rowFaces row j)=rowFaces (fun j=>f (row j)) j:=by exact map_faceArray f _ _ _ _ _ _ _ _ j
noncomputable def modIdeal (c:R):R→+*(R⧸Ideal.span {c}):=Ideal.Quotient.mk _
theorem modIdeal_exact (c a:R):modIdeal c a=0↔c∣a:=by
 rw [modIdeal,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
theorem modIdeal_const (c:R):modIdeal c c=0:=(modIdeal_exact c c).2 (dvd_refl _)
theorem row_shift_mod128 (row sh:Fin 8→R)(j:Fin 8):
 modIdeal (128:R) (row j+128*sh j)=modIdeal (128:R) (row j):=by
 rw [map_add,map_mul,modIdeal_const,zero_mul,add_zero]
theorem rowFaces_shift128 (row sh:Fin 8→R)(j:Fin 7):
 (128:R)∣rowFaces (fun j=>row j+128*sh j) j-rowFaces row j:=by
 apply (modIdeal_exact (128:R) _).1
 rw [map_sub,map_rowFaces,map_rowFaces]
 have he:(fun j=>modIdeal (128:R) (row j+128*sh j))=(fun j=>modIdeal (128:R) (row j)):=funext (row_shift_mod128 row sh)
 rw [he,sub_self]
theorem rowD4_shift128 (row sh:Fin 8→R):
 (128:R)∣rowD4 (fun j=>row j+128*sh j)-rowD4 row:=by
 apply (modIdeal_exact (128:R) _).1
 rw [map_sub,map_rowD4,map_rowD4]
 have he:(fun j=>modIdeal (128:R) (row j+128*sh j))=(fun j=>modIdeal (128:R) (row j)):=funext (row_shift_mod128 row sh)
 rw [he,sub_self]
theorem lift16_shift128 (a b:R)(h:(128:R)∣a-16*b):∃q,a=16*(b+8*q):=by
 rcases h with ⟨q,hq⟩
 exact ⟨q,by linear_combination hq⟩
theorem lift8_shift128 (a b:R)(h:(128:R)∣a-8*b):∃q,a=8*(b+16*q):=by
 rcases h with ⟨q,hq⟩
 exact ⟨q,by linear_combination hq⟩
#print axioms map_seed2small
#print axioms seed2small_weighted
#print axioms rowFaces_weighted
#print axioms rowFaces_shift128
#print axioms rowD4_shift128
end AtlasD6SevenActual
