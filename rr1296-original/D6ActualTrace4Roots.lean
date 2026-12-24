import D6ActualSpectrumJoint
set_option linter.all false
namespace D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K : Type*} [Field K]
def powers (a b c : K) (n : Nat) : K := a^n+b^n+c^n
theorem physical_traceAt_roots (R a b c : K) (f : Fact K) (n : Nat)
    (hc : f.c=a+b+c) (hB : R*f.B=a*b+a*c+b*c) (hA : R*f.a=a*b*c) :
    tot R (traceAt R f n)=powers a b c n := by
  have reg (n : Nat) : scalarReg R f n = (powers a b c n,powers a b c (n+1),powers a b c (n+2)) := by
    induction n with
    | zero =>
      simp only [scalarReg,powers,pow_zero,pow_one,hc]
      rw [show 2*R*f.B=2*(a*b+a*c+b*c) by rw [←hB]; ring]
      congr 2
      all_goals ring
    | succ n ih =>
      rw [scalarReg,ih]
      simp only [hc,hB,hA,powers,pow_succ]
      congr 2
      all_goals ring
  cases n with
  | zero => norm_num [traceAt,tot,powers]
  | succ n =>
    cases n with
    | zero => simpa [traceAt,tot,powers] using hc
    | succ n =>
      have e := congrArg (fun (p : K×K×K)=>p.2.2) ((actual_trace_register R f n).trans (reg n))
      simpa [traceAt] using e
theorem physical_trace4_roots (R : K) (fs : Fin 4→Fact K) (t : Fin 4→Fin 3→K)
    (hc : ∀ j, (fs j).c=t j 0+t j 1+t j 2)
    (hB : ∀ j, R*(fs j).B=t j 0*t j 1+t j 0*t j 2+t j 1*t j 2)
    (hA : ∀ j, R*(fs j).a=t j 0*t j 1*t j 2) (n : Nat) :
    tot R (trace4 R fs n)=∑ a : JointRoots,(∏ j, t j (a j))^n := by
  rw [actual_trace4]
  have e (j : Fin 4) := physical_traceAt_roots R (t j 0) (t j 1) (t j 2) (fs j) n (hc j) (hB j) (hA j)
  simp only [e]
  have hd : (∑ a : JointRoots,(∏ j, t j (a j))^n) =
      ∏ j : Fin 4, ∑ k : Fin 3, t j k^n := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact (Finset.prod_pow _ _ _).symm
  rw [hd]
  simp [Fin.prod_univ_succ,Fin.sum_univ_succ,powers,mul_assoc,add_assoc]
#print axioms physical_trace4_roots
end D6ActualJbase


