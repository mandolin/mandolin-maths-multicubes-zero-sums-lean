import Lean
namespace RR1296D3DetLaplaceCore
open Lean.Grind
variable {R:Type}[CommRing R]

/-- Sum over 0..n−1 in increasing order. -/
def sumN (v:Nat→R):Nat→R
 | 0=>0
 | n+1=>sumN v n+v n

/-- Remove row 0 and column k, retaining all remaining column order. -/
def minor (M:Nat→Nat→R)(k:Nat)(i j:Nat):R :=
 M (i+1) (if j<k then j else j+1)

/-- Laplace expansion in the original leading column order, over
    arbitrary commutative rings. No division by pivots. -/
def det : Nat→(Nat→Nat→R)→R
 | 0,_=>1
 | n+1,M=>sumN (fun k=>(-1:R)^k*M 0 k*det n (minor M k)) (n+1)

theorem det_zero (M:Nat→Nat→R):det 0 M=1:=rfl
theorem det_one (M:Nat→Nat→R):det 1 M=M 0 0:=by
 simp [det,sumN];grind
theorem det_two (M:Nat→Nat→R):
 det 2 M=M 0 0*M 1 1-M 0 1*M 1 0:=by
 simp [det,sumN,minor];grind

variable {S:Type}[CommRing S]
structure Hom (R S:Type)[CommRing R][CommRing S] where
 f:R→S
 zero:f 0=0
 one:f 1=1
 add:∀ a b,f (a+b)=f a+f b
 neg:∀ a,f (-a)= -f a
 mul:∀ a b,f (a*b)=f a*f b

theorem map_pow (f:Hom R S)(a:R)(n:Nat):
 f.f (a^n)=(f.f a)^n:=by
 induction n with
 | zero=>simp [Semiring.pow_zero,f.one]
 | succ n ih=>simp only [Semiring.pow_succ,f.mul,ih]

theorem map_sum (f:Hom R S)(v:Nat→R)(n:Nat):
 f.f (sumN v n)=sumN (fun k=>f.f (v k)) n:=by
 induction n with
 | zero=>exact f.zero
 | succ n ih=>simp only [sumN,f.add,ih]

theorem map_det (f:Hom R S)(n:Nat)(M:Nat→Nat→R):
 f.f (det n M)=det n (fun i j=>f.f (M i j)):=by
 induction n generalizing M with
 | zero=>exact f.one
 | succ n ih=>
   rw [det,det,map_sum]
   congr 1
   funext k
   rw [f.mul,f.mul,map_pow,f.neg,f.one,ih]
   rfl

theorem sample_nonzero_transfers
 {T:Type}[CommRing T](f:Hom T R)(g:Hom T S)
 (hf:Function.Injective f.f)(n:Nat)(A:Nat→Nat→T)
 (hs:det n (fun i j=>g.f (A i j))≠0):
 det n (fun i j=>f.f (A i j))≠0:=by
 intro h
 have E:f.f (det n A)=f.f 0:=by rw [map_det,h,f.zero]
 have z:det n A=0:=hf E
 apply hs
 rw [←map_det,z,g.zero]

/-- Entries outside the n×n leading block do not affect the determinant. -/
theorem det_congr (n:Nat)(A B:Nat→Nat→R)
 (h:∀ i j,i<n→j<n→A i j=B i j):det n A=det n B:=by
 induction n generalizing A B with
 | zero=>rfl
 | succ n ih=>
   simp only [det]
   have hsum (t:Nat)(ht:t≤n+1):
      sumN (fun k=>(-1:R)^k*A 0 k*det n (minor A k)) t=
      sumN (fun k=>(-1:R)^k*B 0 k*det n (minor B k)) t:=by
     induction t with
     | zero=>rfl
     | succ t jt=>
       have hk:t<n+1:=by omega
       have E:det n (minor A t)=det n (minor B t):=by
         apply ih
         intro i j hi hj
         unfold minor
         apply h
         · omega
         · split <;> omega
       rw [sumN,sumN,jt (by omega),h 0 t (by omega) hk,E]
   exact hsum _ (by omega)

#print axioms det_zero
#print axioms det_one
#print axioms det_two
#print axioms map_pow
#print axioms map_sum
#print axioms map_det
#print axioms sample_nonzero_transfers
#print axioms det_congr
end RR1296D3DetLaplaceCore
