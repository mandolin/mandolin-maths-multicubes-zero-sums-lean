import D6SourceAtlasJoinExisting
import Mathlib.Algebra.BigOperators.Ring.Finset
set_option linter.all false
namespace AtlasD6SevenActual
open Finset
variable {R:Type*}[CommRing R]
def cube (v:Fin 5→R):R:=∑ j,v j^3
def secR (A X:Fin 5→R):R:=∑ j,A j^2*X j
def secQ (A X:Fin 5→R):R:=∑ j,X j^2*A j
def sec (A X:Fin 5→R):Fin 5→R:=fun j=>secR A X*X j-secQ A X*A j
lemma sec_cube (A X:Fin 5→R):
 cube (sec A X)=secR A X^3*cube X-secQ A X^3*cube A:=by
 unfold cube sec secR secQ
 simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,add_zero]
 ring
theorem sec_valid (A X:Fin 5→R)(hA:cube A=0)(hX:cube X=0):cube (sec A X)=0:=by
 rw [sec_cube,hA,hX,mul_zero,mul_zero,sub_zero]
lemma cube_smul (l:R)(v:Fin 5→R):cube (fun j=>l*v j)=l^3*cube v:=by
 unfold cube
 simp only [mul_pow,Finset.mul_sum]
def sevenPowers : Fin 7→Nat := ![28,36,24,24,6,3,16]
def sevenK : ℤ := (128*48^3*9)^8
def sevenProd (n:Fin 7→R):R:=∏ i,n i^sevenPowers i
def omitted (n:Fin 7→R)(i:Fin 7):R:=∏ j ∈ Finset.univ.erase i,n j^sevenPowers j
lemma product_omitted (n:Fin 7→R)(i:Fin 7):sevenProd n=n i^sevenPowers i*omitted n i:=by
 unfold sevenProd omitted
 exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
def weighted (u:Fin 7→R)(a:Fin 7→Fin 5→R):Fin 5→R:=fun j=>∑ i,u i*a i j
theorem seven_scaled_identity (n u:Fin 7→R)(a:Fin 7→Fin 5→R)(raw:Fin 5→R)
 (h:∀i j,n i^sevenPowers i*a i j=raw j)(j:Fin 5):
 sevenProd n*weighted u a j=(∑ i,u i*omitted n i)*raw j:=by
 unfold weighted
 rw [Finset.mul_sum,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro i hi
 rw [product_omitted n i]
 calc
  n i^sevenPowers i*omitted n i*(u i*a i j)=u i*omitted n i*(n i^sevenPowers i*a i j):=by ring
  _=u i*omitted n i*raw j:=by rw [h i j]
theorem seven_scaled_zero [IsDomain R](n u:Fin 7→R)(a:Fin 7→Fin 5→R)(raw out:Fin 5→R)(K l:R)
 (hn:sevenProd n≠0)(hK:K≠0)(hraw:cube raw=0)
 (h:∀i j,n i^sevenPowers i*a i j=raw j)
 (hout:∀j,K*out j=l*weighted u a j):cube out=0:=by
 let M:=sevenProd n
 let c:=∑ i,u i*omitted n i
 have hv:(fun j=>(K*M)*out j)=(fun j=>(l*c)*raw j):=by
   funext j
   calc
    (K*M)*out j=M*(K*out j):=by ring
    _=M*(l*weighted u a j):=by rw [hout]
    _=l*(M*weighted u a j):=by ring
    _=l*(c*raw j):=by rw [seven_scaled_identity n u a raw h j]
    _=(l*c)*raw j:=by ring
 have hc:=congrArg cube hv
 rw [cube_smul,cube_smul,hraw,mul_zero] at hc
 exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ (mul_ne_zero hK hn))
#print axioms sec_valid
#print axioms seven_scaled_identity
#print axioms seven_scaled_zero
end AtlasD6SevenActual
