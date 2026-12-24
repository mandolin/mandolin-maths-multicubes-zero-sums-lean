import RR1296D4B2ActualAdjResidue
import RR1296D4B2ActualEpsAllBasis
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.ZMod.Basic
namespace RR1296D4B2ActualSameQIdealKernel
variable {O S : Type*} [CommRing O] [CommRing S]
/-- Exact same-q specialization of principal Q*R, where rational primes q,r
    are coprime. No assumption that the quotient is already a product of fields. -/
theorem actual_beta_eval_kernel (q r:ℤ) (f:O→+*S) (ev:S→+*ZMod q.natAbs)
    (h_f : Function.Surjective f) (hq:f (q:O)=0) (hcr:IsCoprime q r)
    (Q R:Ideal O) (hQ:∀ z:O,z∈Q↔ev (f z)=0) (hr:(r:O)∈R)
    (beta:O) (hprincipal:Q*R=Ideal.span ({beta}:Set O)) :
    ∀ z:S,ev z=0↔∃ y:S,z=f beta*y := by
  intro z
  constructor
  · intro h
    obtain ⟨w,rfl⟩:=h_f z
    have hw:w∈Q := (hQ w).2 h
    have H:w*(r:O)∈Ideal.span ({beta}:Set O) := by
      rw [←hprincipal];exact Ideal.mul_mem_mul hw hr
    obtain ⟨t,ht⟩:=Ideal.mem_span_singleton.mp H
    obtain ⟨a,b,hab⟩:=hcr
    have H1 : (a:O)*(q:O)+(b:O)*(r:O)=1 := by
      have E:=congrArg (fun t:ℤ=>(t:O)) hab
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_one] using E
    have H2 := congrArg f (show w=(a:O)*(q:O)*w+(b:O)*(w*(r:O)) by linear_combination -w*H1)
    rw [ht] at H2
    simp only [map_add,map_mul,hq,mul_zero,zero_mul,zero_add] at H2
    refine ⟨f (b:O)*f t,?_⟩
    calc f w=f (b:O)*(f beta*f t) := H2
       _=f beta*(f (b:O)*f t) := by ring
  · rintro ⟨y,rfl⟩
    have hb:beta∈Q := by
      apply Ideal.mul_le_left (I:=Q) (J:=R)
      rw [hprincipal]
      exact Ideal.subset_span (by simp)
    rw [map_mul,(hQ beta).1 hb,zero_mul]
variable {K : Type*} [Field K] [Algebra K S]
/-- The explicit old-basis eigen-idempotent gives the entire beta kernel when
    the principal-ideal reduction above supplies range = eval kernel. -/
theorem actual_beta_kernel_span (B E:S) (ev:S→ₐ[K]K)
    (hE:ev E=1) (heig:∀ z:S,z*E=algebraMap K S (ev z)*E)
    (hrange:∀ z:S,ev z=0↔∃ y:S,z=B*y) :
    B*E=0 ∧ (∀ z:S,B*z=0→∃ a:K,z=algebraMap K S a*E) := by
  have hB:ev B=0 := (hrange B).2 ⟨1,by simp⟩
  constructor
  · rw [heig B,hB,map_zero,zero_mul]
  · intro z hz
    have H:ev (1-E)=0 := by simp [hE]
    obtain ⟨t,ht⟩:=(hrange (1-E)).1 H
    refine ⟨ev z,?_⟩
    calc z=z*1 := by ring
       _=z*(1-E)+z*E := by ring
       _=algebraMap K S (ev z)*E := by rw [ht,show z*(B*t)=(B*z)*t by ring,hz,heig z,zero_mul,zero_add]
#print axioms actual_beta_eval_kernel
#print axioms actual_beta_kernel_span
end RR1296D4B2ActualSameQIdealKernel


