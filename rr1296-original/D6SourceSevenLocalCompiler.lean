import D6SourceSevenSplitAxes
import D6SourceSevenFacesSeed
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def seedFace (U V t h d m D a b e x y z:R):Fin 5→R:=
 coreSeed U V t h D m (seedR U V d a b e x y z) (seedI U V d a b e x y z) (seedJ U V d a b e x y z)
theorem seedFace_scale (U V t h d m D a b e x y z s:R):
 seedFace U V t h d m (s*D) (s*a) (s*b) (s*e) (s*x) (s*y) (s*z)=
 fun j=>s^3*seedFace U V t h d m D a b e x y z j:=by
 funext j
 fin_cases j <;> simp [seedFace,coreSeed,seedR,seedI,seedJ,N,psi] <;> ring
def secTriple (A L1 L2 W:Fin 5→R):Fin 5→R:=sec A (sec L1 (sec L2 W))
theorem secTriple_scale (A L1 L2 W:Fin 5→R)(s:R):
 secTriple A L1 L2 (fun j=>s*W j)=fun j=>s^8*secTriple A L1 L2 W j:=by
 unfold secTriple
 rw [sec_scale_right,sec_scale_right,sec_scale_right]
 funext j
 ring
theorem local_first_cut (A L1 L2 W q:Fin 5→R)(s:R)(k:Nat)
 (hq:sec L2 W=fun j=>s^k*q j):
 secTriple A L1 L2 (fun j=>s^3*W j)=fun j=>s^(24+4*k)*sec A (sec L1 q) j:=by
 unfold secTriple
 rw [sec_scale_right,hq]
 have h:(fun j:Fin 5=>(s^3)^2*(s^k*q j))=(fun j:Fin 5=>s^(6+k)*q j):=by
   funext j
   rw [pow_add]
   ring
 rw [h,sec_scale_right,sec_scale_right]
 funext j
 rw [←pow_mul,←pow_mul,show (6+k)*(2*2)=24+4*k by omega]
theorem local_seed_cut (A L1 L2 W q:Fin 5→R)(s:R)(k:Nat)
 (hq:W=fun j=>s^k*q j):
 secTriple A L1 L2 W=fun j=>s^(8*k)*secTriple A L1 L2 q j:=by
 rw [hq,secTriple_scale]
 funext j
 rw [←pow_mul,Nat.mul_comm]
theorem local_second_cut (A L1 L2 W q:Fin 5→R)(s:R)(k:Nat)
 (hq:sec L1 (sec L2 W)=fun j=>s^k*q j):
 secTriple A L1 L2 W=fun j=>s^(2*k)*sec A q j:=by
 unfold secTriple
 rw [hq,sec_scale_right]
 funext j
 rw [←pow_mul,Nat.mul_comm]
#print axioms seedFace_scale
#print axioms local_first_cut
#print axioms local_seed_cut
#print axioms local_second_cut
end AtlasD6SevenActual


