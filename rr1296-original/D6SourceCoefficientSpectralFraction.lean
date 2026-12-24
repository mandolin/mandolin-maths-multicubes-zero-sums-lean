import D6CleanPolySpectral
import D6SourceSevenGammaInterfaceDomain
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
set_option linter.all false
namespace AtlasD6CoefficientSpectrum
open MvPolynomial
abbrev R:=MvPolynomial (Fin 13) ℤ
abbrev P:=MvPolynomial (Fin 13) ℚ
abbrev K:=FractionRing R
noncomputable section
local instance : CharZero K where
 cast_injective := by
  intro m n h
  apply (Nat.cast_injective (R:=R))
  apply IsFractionRing.injective R K
  simpa using h
def castP:R→+*P:=MvPolynomial.map (Int.castRingHom ℚ)
def f:P→+*K:=MvPolynomial.eval₂Hom (Rat.castHom K) (fun i=>algebraMap R K (X i))
theorem f_cast (p:R):f (castP p)=algebraMap R K p:=by
 have h:f.comp castP=algebraMap R K:=by
  ext j
  · simp [f,castP]
  · simp [f,castP]
 exact congrArg (fun g:R→+*K=>g p) h
abbrev M:Submonoid R:=(nonZeroDivisors ℤ).map (MvPolynomial.C (σ:=Fin 13))
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem f_inj : Function.Injective f:=by
 apply (injective_iff_map_eq_zero f).mpr
 intro p hp
 letI : IsLocalization M P:=MvPolynomial.isLocalization (nonZeroDivisors ℤ) ℚ
 obtain ⟨⟨a,b⟩,hab⟩:=IsLocalization.surj M p
 change p*castP b=castP a at hab
 have ha:algebraMap R K a=0:=by
   rw [←f_cast,←hab,map_mul,hp,zero_mul]
 have ha0:a=0:=IsFractionRing.injective R K (by simpa using ha)
 rw [ha0,map_zero] at hab
 have hb:(castP b)≠0:=by
   have h:=b.property
   obtain ⟨z,hz,hzb⟩:=h
   have hne:z≠0:=nonZeroDivisors.ne_zero hz
   rw [←hzb]
   simp [castP,hne]
 exact (mul_eq_zero.mp hab).resolve_right hb
theorem ep_from_X_mul {p:R}{q:P}(h:castP p=X (0:Fin 13)*q):∃ b:R,castP b=q:=by
 refine ⟨p.divMonomial (Finsupp.single (0:Fin 13) 1),?_⟩
 ext m
 rw [castP,MvPolynomial.coeff_map,MvPolynomial.coeff_divMonomial]
 have he:=congrArg (MvPolynomial.coeff (Finsupp.single (0:Fin 13) 1+m)) h
 rw [castP,MvPolynomial.coeff_map,MvPolynomial.coeff_X_mul] at he
 exact he
#print axioms f_cast
#print axioms f_inj
#print axioms ep_from_X_mul
end
end AtlasD6CoefficientSpectrum
