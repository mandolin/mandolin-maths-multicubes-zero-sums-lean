import D6GenericLabelRows
namespace AtlasD6GenericLabelPacks
open Polynomial Matrix Finset AtlasD6GenericLabelRows
open D6FormalActualPorts D6LiteralTapes D6Tag1PhysicalVmat D6ActualVmat D6ActualProjectedTagOne
abbrev msize (n:Nat):Nat:=(n+1+(n-1))+(n-3)
def mono (n:Nat):Fin (msize n)→Nat×Fin 3:=
 Fin.addCases (Fin.addCases (fun i:Fin (n+1)=>(i.val,0)) (fun i:Fin (n-1)=>(i.val,1))) (fun i:Fin (n-3)=>(i.val,2))
def ixA (n:Nat)(i:Fin (n+1)):Fin (msize n):=Fin.castAdd (n-3) (Fin.castAdd (n-1) i)
def ixB (n:Nat)(i:Fin (n-1)):Fin (msize n):=Fin.castAdd (n-3) (Fin.natAdd (n+1) i)
def ixC (n:Nat)(i:Fin (n-3)):Fin (msize n):=Fin.natAdd (n+1+(n-1)) i
lemma monoA (n:Nat)(i:Fin (n+1)):mono n (ixA n i)=(i.val,0):=by simp [mono,ixA]
lemma monoB (n:Nat)(i:Fin (n-1)):mono n (ixB n i)=(i.val,1):=by simp [mono,ixB]
lemma monoC (n:Nat)(i:Fin (n-3)):mono n (ixC n i)=(i.val,2):=by simp [mono,ixC]
variable {K:Type*}[Field K]
theorem label_scalar_packs (n:Nat)(k:Fin (msize n)→K)(z:K[X]):
 (∑ i : Fin (msize n),C (k i)*X^(mono n i).1*z^(mono n i).2.val)=
 polyOf (fun i=>k (ixA n i))+polyOf (fun i=>k (ixB n i))*z+polyOf (fun i=>k (ixC n i))*z^2:=by
 unfold msize
 rw [Fin.sum_univ_add,Fin.sum_univ_add]
 unfold polyOf
 change ((∑ i:Fin (n+1),C (k (ixA n i))*X^(mono n (ixA n i)).1*z^(mono n (ixA n i)).2.val)+
  (∑ i:Fin (n-1),C (k (ixB n i))*X^(mono n (ixB n i)).1*z^(mono n (ixB n i)).2.val))+
  (∑ i:Fin (n-3),C (k (ixC n i))*X^(mono n (ixC n i)).1*z^(mono n (ixC n i)).2.val)=_
 simp only [monoA,monoB,monoC,Prod.fst,Prod.snd,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one,Finset.sum_mul]
 rfl
#print axioms label_scalar_packs
end AtlasD6GenericLabelPacks