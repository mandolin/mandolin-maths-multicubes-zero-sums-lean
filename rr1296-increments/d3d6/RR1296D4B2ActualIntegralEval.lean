import RR1296D4B2ActualScalarEll
import RR1296D4B2ActualEmbed96
namespace RR1296D4B2ActualIntegralEval
open RR1296D4B2ActualScalarEll RR1296D4B2ActualMaskBasis
open scoped BigOperators
variable {S : Type*} [CommRing S]
/-- t0 substitutions in the original tower are not ring maps over integers;
    use the integral coefficient evaluation with odd t0 and take residues only. -/
theorem actual_scalar_ell_without_integral_ring_map {T : Type*} (r:ℕ) [NeZero r]
    (x bar : S) (phi : S→+ℤ) (hx : bar*x=(r:S))
    (eval : S→+*ZMod r) (hker : ∀ z,eval z=0→∃ y,z=x*y) (h1 : rho bar phi 1=1)
    (lowerEval : T→S) (beta : T) (hbeta : eval (lowerEval beta)=0) :
    ∃ l : ℤ,rho bar phi (lowerEval beta)=(r:ℤ)*l := by
  have EH := actual_rho_kernel_factor r x bar phi hx eval hker h1 (lowerEval beta)
  rw [hbeta,ZMod.intCast_zmod_eq_zero_iff_dvd] at EH
  exact EH
def actualIntegralScalar (a : Fin 16→S) (tval : Fin 4→ℤ) (mask : Fin 16→Fin 4→ℤ) : S :=
  ∑ k : Fin 16,a k*∏ j : Fin 4,(mask k j * tval j + (1-mask k j):ℤ)
theorem actual_eval_mod_factor (r:ℕ) (a : Fin 16→S) (tval : Fin 4→ℤ) (mask : Fin 16→Fin 4→ℤ) (ev:S→+*ZMod r) :
    ev (actualIntegralScalar a tval mask)=∑ k : Fin 16,ev (a k)*∏ j : Fin 4,(((mask k j:ℤ):ZMod r)*(tval j:ZMod r)+(1-(mask k j:ZMod r))) := by
  unfold actualIntegralScalar
  simp only [map_sum,map_mul,map_prod,map_add,map_sub,map_one,map_intCast,Int.cast_prod,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_one]
#print axioms actual_scalar_ell_without_integral_ring_map
#print axioms actual_eval_mod_factor
end RR1296D4B2ActualIntegralEval



