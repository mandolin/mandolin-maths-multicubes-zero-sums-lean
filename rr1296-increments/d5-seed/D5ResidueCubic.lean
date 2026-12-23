import D5LocalHensel
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.Separable
namespace D5ResidueCubic
open Polynomial
variable {K:Type*}[Field K]

noncomputable def cub (d:K):Polynomial K:=X^3-C d

theorem cub_separable (d:K)(hd:d≠0)(h3:(3:K)≠0):(cub d).Separable:=by
  exact separable_X_pow_sub_C d (n:=3) h3 hd

/-- The actual cubic quotient decomposes into the original factors by
    the CRT. No passage to a larger splitting field. -/
noncomputable def cubCRT {ι:Type*}[Fintype ι](d:K)(f:ι→Polynomial K)
    (hprod:∏ i,f i=cub d)(hc:Pairwise fun i j=>IsCoprime (f i) (f j)) :
    AdjoinRoot (cub d) ≃+* (∀ i,AdjoinRoot (f i)) := by
  let I:ι→Ideal (Polynomial K):=fun i=>Ideal.span {f i}
  have hI:Pairwise (fun i j=>IsCoprime (I i) (I j)):=fun i j h=> (Ideal.isCoprime_span_singleton_iff _ _).2 (hc h)
  have heq:Ideal.span {cub d}=⨅ i,I i:=by
    rw [←hprod,←Ideal.iInf_span_singleton (fun i j h=>hc h)]
  exact (Ideal.quotEquivOfEq heq).trans (Ideal.quotientInfRingEquivPiQuotient I hI)

theorem cubCRT_mk {ι:Type*}[Fintype ι](d:K)(f:ι→Polynomial K)
    (hprod:∏ i,f i=cub d)(hc:Pairwise fun i j=>IsCoprime (f i) (f j))
    (p:Polynomial K)(i:ι):
    cubCRT d f hprod hc (AdjoinRoot.mk (cub d) p) i=AdjoinRoot.mk (f i) p := by
  rfl

/-- Simultaneous local square roots in each specified factor become one
    square root in the original cubic quotient. -/
theorem cubCRT_square {ι:Type*}[Fintype ι](d:K)(f:ι→Polynomial K)
    (hprod:∏ i,f i=cub d)(hc:Pairwise fun i j=>IsCoprime (f i) (f j))
    (p:Polynomial K)
    (h:∀ i,∃ r:AdjoinRoot (f i),r^2=AdjoinRoot.mk (f i) p):
    ∃ r:AdjoinRoot (cub d),r^2=AdjoinRoot.mk (cub d) p := by
  classical
  choose r hr using h
  let e:=cubCRT d f hprod hc
  refine ⟨e.symm r,e.injective ?_⟩
  rw [map_pow,e.apply_symm_apply]
  ext i
  exact (hr i).trans (cubCRT_mk d f hprod hc p i).symm

#print axioms cub_separable
#print axioms cubCRT
#print axioms cubCRT_mk
#print axioms cubCRT_square
end D5ResidueCubic
