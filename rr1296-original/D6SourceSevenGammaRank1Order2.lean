import D6SourceSevenGammaNorm
import D6SourceSevenNslot
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R]
theorem gamma_rank1_order2 (α K:R)(d a b e:R[X])
 (hd:d.eval 0=4*α^3)(ha:a.eval 0=K*α^2)(hb:b.eval 0=K*α)(he:e.eval 0=K):
 X^2∣N d a b e:=by
 rw [Polynomial.X_pow_dvd_iff]
 intro n hn
 have h:n=0∨n=1:=by omega
 rcases h with rfl|rfl
 · rw [Polynomial.coeff_zero_eq_eval_zero]
   simp [N,hd,ha,hb,he]
   ring
 · rw [coeff_one_deriv]
   simp [N,derivative_mul,derivative_pow,hd,ha,hb,he]
   ring
#print axioms gamma_rank1_order2
end AtlasD6SevenActual
