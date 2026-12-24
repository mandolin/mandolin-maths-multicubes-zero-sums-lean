import RR1296D4B2ActualSpectralWitness
namespace RR1296D4B2ActualSpectralHi
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum RR1296D4B2ActualSpectralWitness
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
theorem actual_e_hi_zero (r : K) (n:Nat) : (newtonReg r (trace4 r fs) n).hi=0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn:n=0
    · subst n; rw [newtonReg];rfl
    · rw [actual_newtonReg_read r (trace4 r fs) n hn]
      unfold newtonSum divP sumP
      change (∑ k : Fin n,(scale (mul r (newtonReg r (trace4 r fs) (n-(k.val+1))) (trace4 r fs (k.val+1))) ((-1:K)^k.val)).hi)/(n:K)=0
      have H : (∑ k : Fin n,(scale (mul r (newtonReg r (trace4 r fs) (n-(k.val+1))) (trace4 r fs (k.val+1))) ((-1:K)^k.val)).hi)=0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [trace4_one r (k.val+1) (by omega)]
        have Hk:=ih (n-(k.val+1)) (by omega)
        simp [scale,mul,Hk]
      rw [H,zero_div]
theorem actual_e_pair (r : K) (n:Nat) : newtonReg r (trace4 r fs) n=⟨if n≤1 then 1 else 0,0⟩ := by
  have H:=en_closed r n
  have Hh:=actual_e_hi_zero r n
  unfold en tot at H
  rw [Hh,mul_zero,add_zero] at H
  cases h: newtonReg r (trace4 r fs) n
  rw [h] at H Hh
  simp_all
#print axioms actual_e_hi_zero
#print axioms actual_e_pair
end RR1296D4B2ActualSpectralHi

