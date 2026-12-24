import D5RayActualResidueSquare
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Localization.Away.Basic
namespace D5RayPrimeLocalization
variable {S K L:Type*}[CommRing S][Field K][Field L]
/-- Single fixed-denominator localization. Same element, same denominator,
same map for all six conjugate values. -/
noncomputable def frac (n a:S):Localization.Away n:=Localization.mk a ⟨n^1,1,rfl⟩
noncomputable def awayMap (j:S→+*L)(n:S)(hn:j n≠0):Localization.Away n→+*L:=
  Localization.awayLift j n (isUnit_iff_exists_inv.mpr ⟨(j n)⁻¹,mul_inv_cancel₀ hn⟩)
theorem away_frac (j:S→+*L)(n a:S)(hn:j n≠0):
    awayMap j n hn (frac n a)=j a / j n:=by
  unfold awayMap frac
  rw [Localization.awayLift_mk j n a (j n)⁻¹ (mul_inv_cancel₀ hn) 1]
  simp [div_eq_mul_inv]
theorem awayMap_inj (j:S→+*L)(hJ:Function.Injective j)(n:S)(hn:j n≠0):
    Function.Injective (awayMap j n hn):=by
  apply (IsLocalization.lift_injective_iff _).2
  intro x y
  constructor
  · intro H
    have HH:=congrArg (awayMap j n hn) H
    simpa [awayMap,Localization.awayLift,IsLocalization.Away.lift_eq] using HH
  · intro H
    rw [hJ H]
variable (p:ℕ)[ExpChar K p]
theorem frac_frobenius (r:S→+*K)(n a:S)(hn:r n≠0)(σ:S→+*S)
    (hnfix:σ n=n)(hF:∀a,frobenius K p (r a)=r (σ a)):
    frobenius K p (awayMap r n hn (frac n a))=awayMap r n hn (frac n (σ a)):=by
  rw [away_frac,away_frac,map_div₀,hF,hF,hnfix]
variable {B:Type*}[CommRing B][Algebra B S]
attribute [local instance] Ideal.Quotient.field
theorem arithmetic_frac_frob (Q:Ideal S)[Q.IsMaximal][ExpChar (S⧸Q) p]
    (σ:S→ₐ[B]S)(hσ:σ.IsArithFrobAt Q)
    (hcard:Nat.card (B⧸Q.under B)=p)(n a:S)(hn:n∉Q)(hN:σ n=n):
    let r:=Ideal.Quotient.mk Q
    let h:=fun h=>hn (Ideal.Quotient.eq_zero_iff_mem.mp h)
    frobenius (S⧸Q) p (awayMap r n h (frac n a))=awayMap r n h (frac n (σ a)):=by
  apply frac_frobenius p _ _ _ _ σ.toRingHom hN
  intro x
  rw [frobenius_def,←hcard]
  exact (hσ.mk_apply x).symm
#print axioms away_frac
#print axioms awayMap_inj
#print axioms frac_frobenius
#print axioms arithmetic_frac_frob
end D5RayPrimeLocalization

