import D6CleanPortMap
set_option linter.all false
namespace AtlasD6SourceRootRelabel
open D6FormalActualPorts
variable {I J A K:Type*}[Fintype I][Fintype J][CommRing A][Field K]
noncomputable section
open Classical
def denRelabel (e:I↪J)(b:I→Nat)(j:J):Nat:=if h:∃i,e i=j then b (Classical.choose h) else 0
lemma denRelabel_in (e:I↪J)(b:I→Nat)(i:I):denRelabel e b (e i)=b i:=by
 unfold denRelabel
 let h:∃k,e k=e i:=⟨i,rfl⟩
 rw [dif_pos h]
 congr 1
 exact e.injective (Classical.choose_spec h)
lemma denRelabel_out (e:I↪J)(b:I→Nat)(j:J)(h:¬∃i,e i=j):denRelabel e b j=0:=by simp [denRelabel,h]
def portRelabel (e:I↪J)(p:Port I A):Port J A:=⟨p.num,denRelabel e p.den⟩
lemma denRelabel_const (e:I↪J):denRelabel e (fun _=>0)=(fun _=>0):=by funext j;unfold denRelabel;split <;> rfl
lemma denRelabel_add (e:I↪J)(b c:I→Nat):
 denRelabel e (fun i=>b i+c i)=fun j=>denRelabel e b j+denRelabel e c j:=by
 funext j
 unfold denRelabel
 split_ifs <;> rfl
lemma denRelabel_max (e:I↪J)(b c:I→Nat):
 denRelabel e (fun i=>max (b i) (c i))=fun j=>max (denRelabel e b j) (denRelabel e c j):=by
 funext j
 unfold denRelabel
 split_ifs <;> rfl
lemma denRelabel_sub (e:I↪J)(b c:I→Nat):
 denRelabel e (fun i=>b i-c i)=fun j=>denRelabel e b j-denRelabel e c j:=by
 funext j
 unfold denRelabel
 split_ifs <;> rfl
lemma denRelabel_mul (e:I↪J)(b:I→Nat)(n:Nat):
 denRelabel e (fun i=>b i*n)=fun j=>denRelabel e b j*n:=by
 funext j
 unfold denRelabel
 split_ifs <;> simp
lemma portRelabel_const (e:I↪J)(a:A):portRelabel e (pConst (I:=I) a)=pConst a:=by simp [portRelabel,pConst,denRelabel_const]
lemma portRelabel_mul (e:I↪J)(p q:Port I A):portRelabel e (pMul p q)=pMul (portRelabel e p) (portRelabel e q):=by simp [portRelabel,pMul,denRelabel_add]
lemma portRelabel_neg (e:I↪J)(p:Port I A):portRelabel e (pNeg p)=pNeg (portRelabel e p):=rfl
lemma portRelabel_pow (e:I↪J)(p:Port I A)(n:Nat):portRelabel e (pPow p n)=pPow (portRelabel e p) n:=by simp [portRelabel,pPow,denRelabel_mul]
theorem monRelabel (e:I↪J)(D:J→A)(b:I→Nat):m D (denRelabel e b)=m (D∘e) b:=by
 classical
 unfold m
 calc
  _=∏j∈Finset.univ.map e,D j^denRelabel e b j:=by
   symm
   apply Finset.prod_subset (Finset.subset_univ _)
   intro j hj hn
   rw [denRelabel_out e b j (fun ⟨i,hi⟩=>hn (Finset.mem_map.mpr ⟨i,Finset.mem_univ i,hi⟩)),pow_zero]
  _=_:=by rw [Finset.prod_map];simp only [denRelabel_in,Function.comp_apply]
lemma flatRelabel (e:I↪J)(D:J→A)(p:Port I A)(b:I→Nat):
 flat D (portRelabel e p) (denRelabel e b)=flat (D∘e) p b:=by
 unfold flat portRelabel
 rw [←denRelabel_sub,monRelabel]
lemma addRelabel (e:I↪J)(D:J→A)(p q:Port I A):
 portRelabel e (pAdd (D∘e) p q)=pAdd D (portRelabel e p) (portRelabel e q):=by
 unfold pAdd
 let c:=fun i=>max (p.den i) (q.den i)
 let c':=fun j=>max (denRelabel e p.den j) (denRelabel e q.den j)
 have hc:c'=denRelabel e c:=(denRelabel_max e p.den q.den).symm
 change (⟨flat (D∘e) p c+flat (D∘e) q c,denRelabel e c⟩:Port J A)=⟨flat D (portRelabel e p) c'+flat D (portRelabel e q) c',c'⟩
 rw [hc,flatRelabel,flatRelabel]
theorem valueRelabel (φ:A→+*K)(e:I↪J)(D:J→A)(p:Port I A):
 value φ D (portRelabel e p)=value φ (D∘e) p:=by
 unfold value portRelabel
 rw [monRelabel]
#print axioms addRelabel
#print axioms valueRelabel
end
end AtlasD6SourceRootRelabel