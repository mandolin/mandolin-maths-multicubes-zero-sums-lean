import Lean
namespace D6SourceWidenCore
def shift (n j:Nat):Nat := if j<n+1 then j else if j<2*n then j+1 else j+2
def newCol (n g j:Nat):Nat := shift n j + (if g=1 then 1 else 0)
def hole (n g k:Nat):Nat :=
 if g=1 then if k=0 then 0 else if k=1 then n+2 else 2*n+2
 else if k=0 then n+1 else if k=1 then 2*n+1 else 3*n-1
def keepCol (n g j:Nat):Bool:= !decide (j=hole n g 0 ∨ j=hole n g 1 ∨ j=hole n g 2)
theorem newCol_injective (n g a b:Nat)(h:newCol n g a=newCol n g b):a=b:=by
 by_cases hg:g=1 <;> by_cases ha:a<n+1 <;> by_cases hb:b<n+1 <;> by_cases ha2:a<2*n <;> by_cases hb2:b<2*n <;> simp [newCol,shift,hg,ha,hb,ha2,hb2] at h <;> omega
theorem newCol_lt (n g j:Nat)(hj:j<3*n-3):newCol n g j<3*n:=by
 by_cases hg:g=1 <;> by_cases h1:j<n+1 <;> by_cases h2:j<2*n <;> simp [newCol,shift,hg,h1,h2] <;> omega
theorem keep_old (n g j:Nat)(hn:4≤n)(hj:j<3*n-3):keepCol n g (newCol n g j)=true:=by
 by_cases hg:g=1 <;> by_cases h1:j<n+1 <;> by_cases h2:j<2*n <;> simp [keepCol,hole,newCol,shift,hg,h1,h2] <;> omega
theorem hole_or_old (n g k:Nat)(hn:4≤n)(hk:k<3*n):
 (∃j:Nat,j<3*n-3 ∧ newCol n g j=k) ∨ (∃j:Nat,j<3 ∧ hole n g j=k):=by
 by_cases hg:g=1
 · by_cases h0:k=0
   · right;exact ⟨0,by omega,by simp [hole,hg,h0]⟩
   by_cases hA:k=n+2
   · right;exact ⟨1,by omega,by simp [hole,hg,hA]⟩
   by_cases hB:k=2*n+2
   · right;exact ⟨2,by omega,by simp [hole,hg,hB]⟩
   by_cases h1:k<n+2
   · left;refine ⟨k-1,by omega,?_⟩
     have H:k-1<n+1:=by omega
     simp [newCol,shift,hg,H];omega
   by_cases h2:k<2*n+2
   · left;refine ⟨k-2,by omega,?_⟩
     have H1:¬ k-2<n+1:=by omega
     have H2:k-2<2*n:=by omega
     simp [newCol,shift,hg,H1,H2];omega
   · left;refine ⟨k-3,by omega,?_⟩
     have H1:¬ k-3<n+1:=by omega
     have H2:¬ k-3<2*n:=by omega
     simp [newCol,shift,hg,H1,H2];omega
 · by_cases hA:k=n+1
   · right;exact ⟨0,by omega,by simp [hole,hg,hA]⟩
   by_cases hB:k=2*n+1
   · right;exact ⟨1,by omega,by simp [hole,hg,hB]⟩
   by_cases hC:k=3*n-1
   · right;exact ⟨2,by omega,by simp [hole,hg,hC]⟩
   by_cases h1:k<n+1
   · left;exact ⟨k,by omega,by simp [newCol,shift,hg,h1]⟩
   by_cases h2:k<2*n+1
   · left;refine ⟨k-1,by omega,?_⟩
     have H1:¬ k-1<n+1:=by omega
     have H2:k-1<2*n:=by omega
     simp [newCol,shift,hg,H1,H2];omega
   · left;refine ⟨k-2,by omega,?_⟩
     have H1:¬ k-2<n+1:=by omega
     have H2:¬ k-2<2*n:=by omega
     simp [newCol,shift,hg,H1,H2];omega
def monPair (n j:Nat):Nat×Nat :=
 if j<n+1 then (j,0) else if j<2*n then (j-(n+1),1) else (j-2*n,2)
theorem monPair_widen (n g j:Nat)(hn:4≤n):
 monPair (n+1) (newCol n g j)=((monPair n j).1+(if g=1 then 1 else 0),(monPair n j).2):=by
 by_cases h1:j<n+1
 · have hN:newCol n g j<(n+1)+1:=by by_cases hg:g=1 <;> simp [newCol,shift,hg,h1] <;> omega
   simp only [monPair,if_pos h1,if_pos hN]
   simp [newCol,shift,h1]
 · by_cases h2:j<2*n
   · have hN1:¬newCol n g j<(n+1)+1:=by by_cases hg:g=1 <;> simp [newCol,shift,hg,h1,h2] <;> omega
     have hN2:newCol n g j<2*(n+1):=by by_cases hg:g=1 <;> simp [newCol,shift,hg,h1,h2] <;> omega
     simp only [monPair,if_neg h1,if_pos h2,if_neg hN1,if_pos hN2]
     by_cases hg:g=1 <;> simp [newCol,shift,hg,h1,h2] <;> omega
   · have hN1:¬newCol n g j<(n+1)+1:=by by_cases hg:g=1 <;> simp [newCol,shift,hg,h1,h2] <;> omega
     have hN2:¬newCol n g j<2*(n+1):=by by_cases hg:g=1 <;> simp [newCol,shift,hg,h1,h2] <;> omega
     simp only [monPair,if_neg h1,if_neg h2,if_neg hN1,if_neg hN2]
     by_cases hg:g=1 <;> simp [newCol,shift,hg,h1,h2] <;> omega
def fast (n g j:Nat):Nat :=
 let m:=monPair n j
 m.1+(if g=1 then 23-n else 0)+(if m.2=0 then 0 else if m.2=1 then 24 else 46)
theorem fast_widen (n g j:Nat)(hn:4≤n)(hnt:n<23):
 fast (n+1) g (newCol n g j)=fast n g j:=by
 unfold fast
 rw [monPair_widen n g j hn]
 dsimp only [Prod.fst,Prod.snd]
 by_cases h:g=1 <;> simp [h] <;> omega
#print axioms newCol_injective
#print axioms newCol_lt
#print axioms keep_old
#print axioms hole_or_old
#print axioms monPair_widen
#print axioms fast_widen
end D6SourceWidenCore