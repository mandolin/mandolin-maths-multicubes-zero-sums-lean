import D6FSpectrum
namespace RR1296D4B2ActualSpectralWitness
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
def fact : Fact K := ⟨1,0,0,0⟩
def fs : Fin 4→Fact K := fun _=>fact
lemma traceReg_one (r : K) (n : Nat) : (trReg r fact n).2.1=⟨1,0⟩ ∧ (trReg r fact n).2.2=⟨1,0⟩ := by
  induction n with
  | zero => simp [trReg,fact]
  | succ n ih => simp only [trReg]; rw [ih.2]; simp [trStep,fact]
lemma traceAt_one (r : K) (n : Nat) (hn:0<n) : traceAt r fact n=⟨1,0⟩ := by
  unfold traceAt
  split_ifs with h0 h1
  · omega
  · simp [fact]
  · exact (traceReg_one r (n-2)).2
lemma trace4_one (r : K) (n : Nat) (hn:0<n) : trace4 r fs n=⟨1,0⟩ := by
  simp [trace4,fs,traceAt_one r n hn,mul]
lemma momReg_one (r : K) (n : Nat) : (momentState r fact n).2.1=1 ∧ (momentState r fact n).2.2=1 := by
  induction n with
  | zero => simp [momentState,fact]
  | succ n ih => simp only [momentState]; rw [ih.2]; simp [fact]
lemma momAt_one (r : K) (n : Nat) : momAt r fact n=if n=0 then 0 else 1 := by
  unfold momAt
  split_ifs
  · rfl
  · rfl
  · exact (momReg_one r (n-2)).2
lemma momProduct_one (r : K) (j : Fin 5) (n : Nat) : momProduct r fs j n=if n=0 then 0 else (-1:K)^n := by
  cases n with
  | zero => fin_cases j <;> simp [momProduct,fs,momAt_one,Fin.prod_univ_succ]
  | succ n => simp [momProduct,fs,momAt_one]
noncomputable def en (r : K) (n : Nat) : K := tot r (newtonReg r (trace4 r fs) n)
lemma en_zero (r:K) : en r 0=1 := by simp [en,newtonReg,tot]
lemma en_recur (r:K) (n:Nat) (hn:0<n) :
    en r n = (∑ k : Fin n,en r (n-(k.val+1))*(-1:K)^k.val)/(n:K) := by
  unfold en
  rw [actual_newtonReg_read r (trace4 r fs) n (by omega),actual_paired_newton_step]
  apply congrArg (fun x : K=>x/(n:K))
  apply Finset.sum_congr rfl
  intro k _
  rw [trace4_one r (k.val+1) (by omega)]; simp [tot]
lemma en_one (r:K) : en r 1=1 := by rw [en_recur r 1 (by omega)]; simp [en_zero]
lemma en_closed (r:K) (n:Nat) : en r n=if n≤1 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn:n≤1
    · rw [if_pos hn]
      have hh : n=0 ∨ n=1 := by omega
      rcases hh with rfl|rfl <;> simp [en_zero,en_one]
    · rw [if_neg hn,en_recur r n (by omega)]
      obtain ⟨m,rfl⟩ : ∃ m:Nat,n=m+2 := ⟨n-2,by omega⟩
      rw [show (∑ k:Fin (m+2),en r (m+2-(k.val+1))*(-1:K)^k.val)=0 from ?_,zero_div]
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
      have H : (∑ i:Fin m,en r (m+2-((i.castSucc.castSucc).val+1))*(-1:K)^i.castSucc.castSucc.val)=0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp only [Fin.val_castSucc]
        rw [ih _ (by omega),if_neg (by omega),zero_mul]
      rw [H]
      simp [en_zero,en_one,pow_succ]
lemma actual_W_closed (r:K) (j:Fin 5) (n:Fin 81) : physicalW r fs j n=if n.val=1 then -1 else 0 := by
  unfold physicalW
  change (∑ k:Fin (n.val+1),momProduct r fs j k.val*en r (n.val-k.val))=_
  simp_rw [momProduct_one,en_closed]
  by_cases hn:n.val=0
  · have e:n=0 := Fin.ext hn; subst n; simp [Fin.sum_univ_succ]
  · by_cases hn1:n.val=1
    · have e:n=1 := Fin.ext hn1
      subst n
      change (∑ k : Fin 2, (if k.val = 0 then 0 else (-1:K)^k.val) * (if 1-k.val≤1 then 1 else 0)) = -1
      norm_num [Fin.sum_univ_two]
    · let m:=n.val-1
      have e:n.val=m+1 := by dsimp [m];omega
      rw [if_neg hn1]
      rw [e]
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last]
      have H : (∑ i:Fin m,(if i.val=0 then 0 else (-1:K)^i.val)*(if m+1-i.val≤1 then 1 else 0))=0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [if_neg (show ¬m+1-k.val≤1 by omega),mul_zero]
      change ((∑ i:Fin m,(if i.val=0 then 0 else (-1:K)^i.val)*(if m+1-i.val≤1 then 1 else 0)) + (if m=0 then 0 else (-1:K)^m)*(if m+1-m≤1 then 1 else 0)) + (if m+1=0 then 0 else (-1:K)^(m+1))*(if m+1-(m+1)≤1 then 1 else 0) = 0
      rw [H]
      have hm : m≠0 := by dsimp [m];omega
      simp [hm,pow_succ]
#print axioms en_closed
#print axioms actual_W_closed
#print axioms trace4_one
#print axioms momProduct_one
#print axioms en_recur
end RR1296D4B2ActualSpectralWitness






