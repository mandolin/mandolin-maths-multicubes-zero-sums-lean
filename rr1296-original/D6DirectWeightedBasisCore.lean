import D6NormBridge
namespace D6DirectWeightedBasisCore
open D6InjectiveRing D6NormBridge
structure Three (R:Type) where
  a:R
  b:R
  c:R
deriving DecidableEq
structure Six (R:Type) where
  lo:Three R
  hi:Three R
deriving DecidableEq
variable {R S:Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing S]
def zero3 : Three R:=⟨0,0,0⟩
def zero6 : Six R:=⟨zero3,zero3⟩
def add3 (x y:Three R):Three R:=⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
def sub3 (x y:Three R):Three R:=⟨x.a-y.a,x.b-y.b,x.c-y.c⟩
def scale3 (a:R)(x:Three R):Three R:=⟨a*x.a,a*x.b,a*x.c⟩
def mul3 (x y:Three R):Three R:=
 ⟨x.a*y.a+2*(x.b*y.c+x.c*y.b),x.a*y.b+x.b*y.a+2*x.c*y.c,x.a*y.c+x.b*y.b+x.c*y.a⟩
def add6 (x y:Six R):Six R:=⟨add3 x.lo y.lo,add3 x.hi y.hi⟩
def scale6 (a:R)(x:Six R):Six R:=⟨scale3 a x.lo,scale3 a x.hi⟩
-- Exact source basis order 1,u,u²,i,iu,iu²; u³=2, i²=-1.
def mul6 (x y:Six R):Six R:=
 ⟨sub3 (mul3 x.lo y.lo) (mul3 x.hi y.hi),add3 (mul3 x.lo y.hi) (mul3 x.hi y.lo)⟩
def eval3 (u:R)(x:Three R):R:=x.a+x.b*u+x.c*u*u
def eval6 (u i:R)(x:Six R):R:=eval3 u x.lo+i*eval3 u x.hi
theorem eval3_add (u:R)(x y:Three R):eval3 u (add3 x y)=eval3 u x+eval3 u y:=by
 unfold eval3 add3;dsimp;grind
theorem eval3_sub (u:R)(x y:Three R):eval3 u (sub3 x y)=eval3 u x-eval3 u y:=by
 unfold eval3 sub3;dsimp;grind
theorem eval3_scale (u a:R)(x:Three R):eval3 u (scale3 a x)=a*eval3 u x:=by
 unfold eval3 scale3;dsimp;grind
theorem eval3_mul (u:R)(hu:u^3=2)(x y:Three R):
 eval3 u (mul3 x y)=eval3 u x*eval3 u y:=by
 unfold eval3 mul3
 dsimp
 grind
theorem eval6_zero (u i:R):eval6 u i (zero6:Six R)=0:=by unfold eval6 eval3 zero6 zero3;dsimp;grind
theorem eval6_add (u i:R)(x y:Six R):eval6 u i (add6 x y)=eval6 u i x+eval6 u i y:=by
 unfold eval6 add6;dsimp;rw [eval3_add,eval3_add];grind
theorem eval6_scale (u i a:R)(x:Six R):eval6 u i (scale6 a x)=a*eval6 u i x:=by
 unfold eval6 scale6;dsimp;rw [eval3_scale,eval3_scale];grind
theorem eval6_mul (u i:R)(hu:u^3=2)(hi:i^2= -1)(x y:Six R):
 eval6 u i (mul6 x y)=eval6 u i x*eval6 u i y:=by
 unfold eval6 mul6;dsimp
 rw [eval3_sub,eval3_add,eval3_mul u hu,eval3_mul u hu,eval3_mul u hu,eval3_mul u hu]
 grind
def map3 (e:Emb R S)(x:Three R):Three S:=⟨e.f x.a,e.f x.b,e.f x.c⟩
def map6 (e:Emb R S)(x:Six R):Six S:=⟨map3 e x.lo,map3 e x.hi⟩
theorem map3_mul (e:Emb R S)(x y:Three R):map3 e (mul3 x y)=mul3 (map3 e x) (map3 e y):=by
 unfold map3 mul3;dsimp;rw [e.add,e.add,e.mul,e.mul,e.add,e.mul,e.mul,D6NormBridge.map_num e 2];simp only [e.mul,e.add,D6NormBridge.map_num e 2]
theorem map3_add (e:Emb R S)(x y:Three R):map3 e (add3 x y)=add3 (map3 e x) (map3 e y):=by
 unfold map3 add3;dsimp;simp only [e.add]
theorem map3_sub (e:Emb R S)(x y:Three R):map3 e (sub3 x y)=sub3 (map3 e x) (map3 e y):=by
 unfold map3 sub3;dsimp;simp only [map_sub]
theorem map3_scale (e:Emb R S)(a:R)(x:Three R):map3 e (scale3 a x)=scale3 (e.f a) (map3 e x):=by
 unfold map3 scale3;dsimp;simp only [e.mul]
theorem map6_add (e:Emb R S)(x y:Six R):map6 e (add6 x y)=add6 (map6 e x) (map6 e y):=by
 unfold map6 add6;dsimp;simp only [map3_add]
theorem map6_scale (e:Emb R S)(a:R)(x:Six R):map6 e (scale6 a x)=scale6 (e.f a) (map6 e x):=by
 unfold map6 scale6;dsimp;simp only [map3_scale]
theorem map6_mul (e:Emb R S)(x y:Six R):map6 e (mul6 x y)=mul6 (map6 e x) (map6 e y):=by
 unfold map6 mul6;dsimp;simp only [map3_mul,map3_sub,map3_add]
theorem map6_zero (e:Emb R S):map6 e (zero6:Six R)=(zero6:Six S):=by unfold map6 map3 zero6 zero3;rw [e.zero]
-- Numerator rows already have one positive scalar denominator per row.
-- W_j is the original production 2^a32^b, T is the original scaled basis.
def rowDot (row:List (Nat×Six R))(W:Nat→R)(T:Nat→Six R):Six R:=
 row.foldl (fun a z=>add6 a (mul6 z.2 (scale6 (W z.1) (T z.1)))) zero6
def rowDotRec (row:List (Nat×Six R))(W:Nat→R)(T:Nat→Six R):Six R:=
 match row with
 | []=>zero6
 | x::xs=>add6 (mul6 x.2 (scale6 (W x.1) (T x.1))) (rowDotRec xs W T)
theorem add6_comm (a b:Six R):add6 a b=add6 b a := by
 cases a;cases b;unfold add6 add3;dsimp;congr 1 <;> congr 1 <;> grind
theorem add6_assoc (a b c:Six R):add6 (add6 a b) c=add6 a (add6 b c) := by
 cases a;cases b;cases c;unfold add6 add3;dsimp;congr 1 <;> congr 1 <;> grind
theorem add6_zero_left (a:Six R):add6 zero6 a=a:=by
 cases a with | mk l h=>cases l;cases h;unfold add6 add3 zero6 zero3;dsimp;congr 1 <;> congr 1 <;> grind
theorem add6_zero_right (a:Six R):add6 a zero6=a:=by rw [add6_comm,add6_zero_left]
theorem rowFold_rec (row:List (Nat×Six R))(W:Nat→R)(T:Nat→Six R)(a:Six R):
 row.foldl (fun acc z=>add6 acc (mul6 z.2 (scale6 (W z.1) (T z.1)))) a=add6 a (rowDotRec row W T) := by
 induction row generalizing a with
 | nil=>simp only [List.foldl_nil,rowDotRec,add6_zero_right]
 | cons x xs ih=>simp only [List.foldl_cons,rowDotRec];rw [ih,add6_assoc]
theorem rowDot_eq (row:List (Nat×Six R))(W:Nat→R)(T:Nat→Six R):rowDot row W T=rowDotRec row W T := by
 unfold rowDot;rw [rowFold_rec,add6_zero_left]
def scalarRow (row:List (Nat×Six R))(W:Nat→R)(T:Nat→Six R)(u i:R):R:=
 match row with
 | []=>0
 | x::xs=>eval6 u i x.2*W x.1*eval6 u i (T x.1)+scalarRow xs W T u i
theorem rowDot_eval (row:List (Nat×Six R))(W:Nat→R)(T:Nat→Six R)(u i:R)(hu:u^3=2)(hi:i^2= -1):
 eval6 u i (rowDotRec row W T)=scalarRow row W T u i := by
 induction row with
 | nil=>exact eval6_zero _ _
 | cons x xs ih=>
  simp only [rowDotRec,scalarRow,eval6_add,eval6_mul u i hu hi,eval6_scale,ih]
  grind
theorem rowDot_map (e:Emb R S)(row:List (Nat×Six R))(W:Nat→R)(T:Nat→Six R):
 map6 e (rowDotRec row W T)=rowDotRec (row.map (fun x=>(x.1,map6 e x.2))) (fun j=>e.f (W j)) (fun j=>map6 e (T j)) := by
 induction row with
 | nil=>exact map6_zero e
 | cons x xs ih=>simp only [rowDotRec,List.map_cons,map6_add,map6_mul,map6_scale,ih]
theorem certified_weighted_row (e:Emb R S)(row:List (Nat×Six R))(W:Nat→R)(T:Nat→Six R)
 (h:rowDotRec row W T=zero6)(u i:S)(hu:u^3=2)(hi:i^2= -1):
 scalarRow (row.map (fun x=>(x.1,map6 e x.2))) (fun j=>e.f (W j)) (fun j=>map6 e (T j)) u i=0:=by
 rw [←rowDot_eval _ _ _ u i hu hi,←rowDot_map,h,map6_zero,eval6_zero]
#print axioms eval3_mul
#print axioms eval6_mul
#print axioms map6_mul
#print axioms rowDot_eq
#print axioms rowDot_eval
#print axioms rowDot_map
#print axioms certified_weighted_row
end D6DirectWeightedBasisCore
