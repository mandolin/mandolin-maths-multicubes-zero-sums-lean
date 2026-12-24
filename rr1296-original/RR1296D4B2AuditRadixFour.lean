import RR1296D4B2AuditRadixDot
import RR1296D4B2AuditPLUIntegerDot
namespace RR1296D4B2AuditRadixFour
open Finset RR1296D4B2AuditRadixDot RR1296D4B2AuditPLUIntegerDot
def dotI (a b:Nat→Int):Nat→Nat→Int
 | _,0=>0
 | k,n+1=>a k*b k+dotI a b (k+1) n
lemma dotI_eq_sum (a b:Nat→Int)(k n:Nat):
 dotI a b k n=∑ j ∈ range n,a (k+j)*b (k+j):=by
 induction n generalizing k with
 |zero=>simp [dotI]
 |succ n ih=>
  rw [dotI,ih,Finset.sum_range_succ']
  simp only [Nat.add_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show k+1+j=k+(j+1) by omega]
def channels (L U:Nat→IPack)(k n:Nat):IPack:=
 ⟨dotI (fun i=>(L i).p) (fun i=>(U i).p) k n,dotI (fun i=>(L i).m) (fun i=>(U i).m) k n,
 dotI (fun i=>(L i).x) (fun i=>(U i).x) k n-dotI (fun i=>(L i).y) (fun i=>(U i).y) k n,
 dotI (fun i=>(L i).x) (fun i=>(U i).y) k n+dotI (fun i=>(L i).y) (fun i=>(U i).x) k n-dotI (fun i=>(L i).y) (fun i=>(U i).y) k n,
 dotI (fun i=>(L i).z) (fun i=>(U i).z) k n-dotI (fun i=>(L i).w) (fun i=>(U i).w) k n,
 dotI (fun i=>(L i).z) (fun i=>(U i).w) k n+dotI (fun i=>(L i).w) (fun i=>(U i).z) k n-dotI (fun i=>(L i).w) (fun i=>(U i).w) k n⟩
lemma ipTail_channels (L U:Nat→Nat→IPack)(r c k n:Nat):
 ipTail L U r c k n=channels (L r) (fun j=>U j c) k n:=by
 induction n generalizing k with
 |zero=>simp [ipTail,ipZero,channels,dotI]
 |succ n ih=>
  rw [ipTail,ih]
  simp [channels,dotI,ipAdd,ipMul]
  <;> ring_nf <;> simp
def natIP (a:Fin 6→Nat):IPack:=⟨a 0,a 1,a 2,a 3,a 4,a 5⟩
lemma dotI_nat (a b:Nat→Nat)(n:Nat):
 dotI (fun i=>(a i:Int)) (fun i=>(b i:Int)) 0 n=(∑i ∈ range n,a i*b i:Nat):=by
 rw [dotI_eq_sum]
 push_cast
 simp
def radixVal (B n A C:Nat):Nat:=(A*C)/B^(n-1)%B
def radixChannels (B n:Nat)(L U:Fin 6→Nat):IPack:=
 let d : Fin 6→Fin 6→Int:=fun i j=>(radixVal B n (L i) (U j):Int)
 ⟨d 0 0,d 1 1,d 2 2-d 3 3,d 2 3+d 3 2-d 3 3,d 4 4-d 5 5,d 4 5+d 5 4-d 5 5⟩
theorem radixChannels_eq (B n p:Nat)(L U:Nat→Fin 6→Nat)(hn:0<n)(hB:n*n*p*p<B)
 (hl:∀i<n,∀j,L i j≤p)(hu:∀i<n,∀j,U i j≤p)
 (A C:Fin 6→Nat)(ha:∀j,A j=pack B n (fun i=>L i j))
 (hc:∀j,C j=pack B n (fun i=>U (n-1-i) j)):
 radixChannels B n A C=channels (fun i=>natIP (L i)) (fun i=>natIP (U i)) 0 n:=by
 have H (i j:Fin 6): (radixVal B n (A i) (C j):Int)=dotI (fun k=>(L k i:Int)) (fun k=>(U k j:Int)) 0 n:=by
  unfold radixVal
  rw [ha,hc]
  have E:=radix_dot B n p (fun k=>L k i) (fun k=>U k j) hn hB (by intro k hk;exact hl k hk i) (by intro k hk;exact hu k hk j)
  exact (congrArg (fun x:Nat=>(x:Int)) E).trans (dotI_nat _ _ n).symm
 simp [radixChannels,channels,natIP,Function.comp_def,H]
#print axioms dotI_eq_sum
#print axioms ipTail_channels
#print axioms radixChannels_eq
end RR1296D4B2AuditRadixFour


