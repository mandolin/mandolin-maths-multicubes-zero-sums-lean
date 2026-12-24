import D5RayActualGroup
import D5RayFullSquareFromFrobenius
namespace D5RayActualReduction
open D5RaySigned D5RayOrbit D5RayActualGroup D5RayFullSquareFromFrobenius Polynomial
variable {E L R K F:Type*}[Field E][Field L][CharZero L][Algebra E L]
variable [CommRing R][Field K][Field F][Fintype F]
variable (p:ℕ)[ExpChar K p]
/-- A single integral model of the six roots carries the actual signed
Galois action through one common reduction map. Here the actual
decomposition-group Frobenius law is a stated input. -/
theorem reduce_signed (D:Data E L)(a:Aut E L)(ι:R→+*L)(hι:Function.Injective ι)(res:R→+*K)
    (t r t' r':Fin 3→R)(ht:∀i,ι (t i)=D.tau i)(hr:∀i,ι (r i)=D.rho i)
    (ht':∀i,ι (t' i)=a (D.tau i))(hr':∀i,ι (r' i)=a (D.rho i))
    (FT:∀i,frobenius K p (res (t i))=res (t' i))
    (FR:∀i,frobenius K p (res (r i))=res (r' i)):
    (∀i,frobenius K p (res (t i))=res (t (pos (encode D a) i)))∧
    (∀i,frobenius K p (res (r i))=signedValue (fun j=>res (r j)) (pos (encode D a) i) (sign (encode D a) i)):=by
  constructor
  · intro i
    rw [FT i]
    congr 1
    apply hι
    rw [ht',ht,(encode_spec D a i).1]
  · intro i
    rw [FR i]
    have H:= (encode_spec D a i).2
    cases hs:sign (encode D a) i
    · have he:r' i=r (pos (encode D a) i):=by
        apply hι
        rw [hr',hr]
        simpa [signedValue,hs] using H
      simp [signedValue,hs,he]
    · have he:r' i= -r (pos (encode D a) i):=by
        apply hι
        rw [hr',map_neg,hr]
        simpa [signedValue,hs] using H
      simp [signedValue,hs,he]
/-- Preserve factorization itself through the integral model before going
to a finite residue field; distinctness then follows from separability. -/
theorem reduce_factor (D:Data E L)(ι:R→+*L)(hι:Function.Injective ι)(res:R→+*K)
    (t:Fin 3→R)(d:R)(hd:ι d= -1/4)(ht:∀i,ι (t i)=D.tau i):
    (X^3-C (res d):K[X])=(X-C (res (t 0)))*(X-C (res (t 1)))*(X-C (res (t 2))):=by
  have H:(X^3-C d:R[X])=(X-C (t 0))*(X-C (t 1))*(X-C (t 2)):=by
    apply Polynomial.map_injective ι hι
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,hd,ht]
    rw [neg_div, map_neg,sub_neg_eq_add]
    exact D5RayActualProduct.cubic_factor D.tau D.tau_inj D.tau_root
  have H':=congrArg (Polynomial.map res) H
  simpa using H'
theorem factor_distinct (d:K)(τ:Fin 3→K)(hD:d≠0)(h3:(3:K)≠0)
    (H:(X^3-C d:K[X])=(X-C (τ 0))*(X-C (τ 1))*(X-C (τ 2))):
    Function.Injective τ:=by
  have hs:(X^3-C d:K[X]).Separable:=separable_X_pow_sub_C d (n:=3) h3 hD
  rw [H] at hs
  have hN:=Polynomial.nodup_roots hs
  rw [roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)),roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))] at hN
  simp only [roots_X_sub_C] at hN
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
#print axioms reduce_signed
#print axioms reduce_factor
#print axioms factor_distinct
end D5RayActualReduction



