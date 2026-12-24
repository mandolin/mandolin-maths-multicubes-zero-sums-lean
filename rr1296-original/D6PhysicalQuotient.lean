import D6PhysicalComp36
set_option linter.all false
namespace D6PhysicalQuotient
open Polynomial D6FormalActualPorts D6LiteralTapes D6ActualMovingTwo
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def quotTape {l : Nat} (d : Fin 364→A) {n : Nat} (b : Nat→PT) (a : Fin l→PT) :
    Fin (l-n)→PT :=
  fun i=>runDV d n b (l-n) (padded (List.ofFn a)) (n+i.val)
theorem numDV_high (n : Nat) (D t : Nat→K) {count k : Nat} (hk : n+count≤k) :
    numDV n D count t k=t k := by
  induction count generalizing t with
  | zero => rfl
  | succ count ih =>
    rw [numDV,ih _ (by omega)]
    simp [numUpdate, show ¬k<count+n by omega]
theorem pref_append_top (f : Nat→K) (n : Nat) :
    pref f (n+1)=pref f n+C (f n)*X^n := by
  ext k
  rw [coeff_add,pref_coeff,pref_coeff,coeff_C_mul,coeff_X_pow]
  rcases lt_trichotomy k n with h|rfl|h
  · simp [h,show k<n+1 by omega,ne_of_lt h,Ne.symm (ne_of_lt h)]
  · simp
  · simp [show ¬k<n+1 by omega,show ¬k<n by omega,ne_of_gt h,ne_of_lt h]
theorem dv_quotient_exact (n count : Nat) (D : K[X]) (t : Nat→K)
    (hD : D.Monic) (hdeg : D.degree=n) (hre : D=pref D.coeff n+X^n) :
    pref (fun k=>numDV n D.coeff count t (n+k)) count=(pref t (n+count))/ₘD := by
  induction count generalizing t with
  | zero =>
    simp only [Nat.add_zero]
    rw [show pref (fun k=>numDV n D.coeff 0 t (n+k)) 0=0 by
      ext k; simp [pref_coeff]]
    symm
    exact (divByMonic_eq_zero_iff hD).2 (hdeg ▸ pref_degree t n)
  | succ i ih =>
    rw [pref_append_top]
    have hi := ih (numUpdate n i D.coeff t)
    rw [numDV] at *
    have hZ : numUpdate n i D.coeff t (n+i)=t (n+i) := by
      have hs : ¬ (i ≤ n + i ∧ n + i < i + n) := by omega
      rw [numUpdate,if_neg hs]
    rw [hi,numDV_high _ _ _ (by omega),hZ]
    let U := pref (numUpdate n i D.coeff t) (n+i)
    let V := pref t (n+(i+1))
    have hs : U=V-C (t (n+i))*(X^i*D) := by
      change pref (numUpdate n i D.coeff t) (n+i)=_
      rw [pref_step,←hre] <;> rfl
    have hu := modByMonic_add_div U D
    have heq : U%ₘD+D*(U/ₘD+C (t (n+i))*X^i)=V := by
      calc
        _ = (U%ₘD+D*(U/ₘD))+D*(C (t (n+i))*X^i) := by ring
        _ = V := by rw [hu,hs]; ring
    change U/ₘD+C (t (n+i))*X^i=V/ₘD
    exact (div_modByMonic_unique _ _ hD ⟨heq,degree_modByMonic_lt U hD⟩).1.symm
#print axioms dv_quotient_exact
end D6PhysicalQuotient


namespace D6PhysicalQuotient
open Polynomial D6FormalActualPorts D6LiteralTapes D6ActualMovingTwo
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
theorem quotTape_exact (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    {l n : Nat} (b : Nat→PT) (a : Fin l→PT) (D : K[X])
    (hm : D.Monic) (hn : D.natDegree=n) (hb : ∀ k,value φ d (b k)=D.coeff k) :
    polyOf (value φ d ∘ quotTape d (n:=n) b a)=polyOf (value φ d ∘ a)/ₘD := by
  have hdeg : D.degree=n := by rw [degree_eq_natDegree hm.ne_zero,hn]
  have H := dv_quotient_exact n (l-n) D (value φ d ∘ padded (List.ofFn a)) hm hdeg
    (D6PhysicalMovingInputs.monic_rejoin D n hm hn)
  rw [pref_tape φ d a _ (by omega)] at H
  rw [←H]
  ext k
  rw [polyOf_coeff,pref_coeff]
  by_cases hk:k<l-n
  · rw [dif_pos hk,if_pos hk]
    change value φ d (runDV d n b (l-n) (padded (List.ofFn a)) (n+k))=_
    have h := congrFun (runDV_values φ d hd n b (l-n) (padded (List.ofFn a))) (n+k)
    rw [show (value φ d ∘ b)=D.coeff by funext i; exact hb i] at h
    exact h
  · rw [dif_neg hk,if_neg hk]
theorem physical_quotient_den_unchanged
    {I : Type*} [Fintype I] (d : I→A) (n c k : Nat) (D t : Nat→Port I A) (hk : n+c≤k) :
    runDV d n D c t k=t k := by
  induction c generalizing t with
  | zero => rfl
  | succ c ih =>
    rw [runDV,ih _ (by omega)]
    unfold updateLow
    have h : ¬ (c ≤ k ∧ k < c+n) := by omega
    rw [if_neg h]
#print axioms quotTape_exact
#print axioms physical_quotient_den_unchanged
end D6PhysicalQuotient


