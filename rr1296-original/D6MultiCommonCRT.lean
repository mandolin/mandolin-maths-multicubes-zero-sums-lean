import D6MultiUpperIdentity
set_option linter.all false
namespace AtlasD6MultiUpper
open Polynomial AdjoinRoot GammaActualUpperCRT GammaActualUpperRemainders
variable {K:Type*}[Field K][CharZero K] {m:Nat}
noncomputable section
def Qi (q:Fin m→K)(i:Fin m):K:=∏j∈Finset.univ.erase i,q j
def Qij (q:Fin m→K)(i j:Fin m):K:=∏k∈(Finset.univ.erase j).erase i,q k
def cRem (D Y:Fin m→K[X])(g0:K[X])(i:Fin m):K[X]:=(Y i-g0)%ₘ(D i)
def commonG (q h:Fin m→K)(c:Fin m→K[X])(g0 tail:K[X]):K[X]:=
 g0+(∑ i,c i*C (h i*Qi q i))+C (∏i,q i)*tail
def commonW (q h t:Fin m→K)(c:Fin m→K[X])(tail:K[X])(i:Fin m):K[X]:=
 c i*C (t i)+C (Qi q i)*tail+∑j∈Finset.univ.erase i,c j*C (h j*Qij q i j)
theorem common_G_congr (q h t:Fin m→K)(D Y:Fin m→K[X])(g0 tail:K[X])(i:Fin m)
 (hinv:Qi q i*h i=1+q i*t i):
 let c:=cRem D Y g0
 mk (D i) (commonG q h c g0 tail)=mk (D i) (Y i)+of (D i) (q i)*mk (D i) (commonW q h t c tail i):=by
 dsimp only
 let P:=D i
 let f:=mk P
 let c:=cRem D Y g0
 have hc:f g0+f (c i)=f (Y i):=by
   unfold c cRem f P
   rw [mk_rem_eq,map_sub]
   ring
 have hi:(∏j∈Finset.univ.erase i,f (C (q j)))*f (C (h i))=1+f (C (q i))*f (C (t i)):=by
   have H:=congrArg (fun x:K=>f (C x)) hinv
   dsimp only [Qi] at H
   simpa only [map_mul,map_add,map_one,map_prod] using H
 have H:=actual_CRT_scalar (fun j=>f (C (q j))) (fun j=>f (C (h j))) (fun j=>f (C (t j))) (fun j=>f (c j))
   (f g0) (f tail) (f (Y i)) i hc hi
 dsimp only at H
 unfold commonG commonW Qi Qij
 simp only [map_add,map_mul,map_sum,map_prod] 
 simpa only [f,P,c,mk_C,mul_assoc] using H
#print axioms common_G_congr
end
end AtlasD6MultiUpper