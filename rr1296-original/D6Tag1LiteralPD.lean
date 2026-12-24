import D6Tag1LiteralUpperObs
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open D6FormalActualPorts Polynomial AdjoinRoot GammaUpperProductionCore
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
def sourcePow (a : Port I A) (n : Nat) : Port I A := ⟨a.num^n,fun i=>a.den i*n⟩
theorem sourcePow_value (φ : A→+*K) (d : I→A) (a : Port I A) (n : Nat) :
    value φ d (sourcePow a n)=value φ d a ^ n := by
  induction n with
  | zero => simpa [sourcePow,pConst] using value_const φ d (1:A)
  | succ n ih =>
    have hh : sourcePow a (n+1)=pMul (sourcePow a n) a := by
      cases a
      simp [sourcePow,pMul,pow_succ,Nat.mul_succ]
    rw [hh,value_mul,ih,pow_succ]
def literalPD (d : I→A) (h b : Port I A) (j : Nat→Port I A) : Nat→Port I A
  | 0 => pConst 0
  | n+1 => pAdd d (pMul b (literalPD d h b j n)) (pMul (sourcePow h n) (j n))
theorem literalPD_value (φ : A→+*K) (d : I→A) (hd : ∀i, φ (d i)≠0)
    (f : K[X]) (hf : f.Monic) (α : AdjoinRoot f) (ψ : Fin f.natDegree→K) (a : AdjoinRoot f)
    (h b : Port I A) (j : Nat→Port I A)
    (hh : value φ d h=obs f hf α ψ 1) (hb : value φ d b=obs f hf α ψ a)
    (hj : ∀ n,value φ d (j n)=jacActual f hf α ψ a (a^(n+1))) (n : Nat) :
    value φ d (literalPD d h b j n)=powerdiff f hf α ψ a n := by
  induction n with
  | zero => simp [literalPD,powerdiff,value_const]
  | succ n ih => rw [literalPD,powerdiff,value_add φ d _ _ hd,value_mul,value_mul,sourcePow_value,ih,hh,hb,hj]
#print axioms literalPD_value
end D6Tag1ActualUpperPorts


