import D6SourceSevenMacro
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
set_option linter.all false
namespace AtlasD6SevenActual
open MvPolynomial
variable {σ:Type*}
noncomputable abbrev modP (p:ℕ):MvPolynomial σ ℤ→+*MvPolynomial σ (ZMod p):=MvPolynomial.map (Int.castRingHom (ZMod p))
theorem coeff_prime_dvd (p:ℕ)(f:MvPolynomial σ ℤ):
 C (p:ℤ) ∣ f ↔ modP p f=0:=by
 exact C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod p)) (p:ℤ) (fun z=>ZMod.intCast_zmod_eq_zero_iff_dvd z p) f
theorem constant_prime (p:ℕ)[Fact p.Prime]:Prime (C (p:ℤ):MvPolynomial σ ℤ):=by
 have hp:p.Prime:=Fact.out
 refine ⟨?_,?_,?_⟩
 · intro h
   have h0:=MvPolynomial.C_injective (σ:=σ) ℤ (h.trans C_0.symm)
   exact hp.ne_zero (by exact_mod_cast h0)
 · intro h
   have hu: IsUnit (modP p (C (p:ℤ):MvPolynomial σ ℤ)):=h.map (modP p)
   have hz:modP p (C (p:ℤ):MvPolynomial σ ℤ)=0:=(coeff_prime_dvd p _).1 (dvd_refl _)
   exact not_isUnit_zero (hz ▸ hu)
 · intro f g h
   have hz:modP p (f*g)=0:=(coeff_prime_dvd p _).1 h
   rw [map_mul] at hz
   exact (mul_eq_zero.mp hz).imp (coeff_prime_dvd p _).2 (coeff_prime_dvd p _).2
theorem gauss_cancel_prime_power (p:ℕ)[Fact p.Prime](k:Nat)(f g:MvPolynomial σ ℤ)
 (hf:modP p f≠0)(h:(C (p:ℤ))^k∣f*g):(C (p:ℤ))^k∣g:=
 (constant_prime (σ:=σ) p).pow_dvd_of_dvd_mul_left k (fun h=>hf ((coeff_prime_dvd p _).1 h)) h
theorem gauss_coeff_power (p:ℕ)[Fact p.Prime](k:Nat)(f g:MvPolynomial σ ℤ)
 (hf:modP p f≠0)(h:∀m,(p:ℤ)^k∣(f*g).coeff m):
 ∀m,(p:ℤ)^k∣g.coeff m:=by
 have h0:C ((p:ℤ)^k)∣f*g:=(C_dvd_iff_dvd_coeff _ _).2 h
 rw [map_pow] at h0
 have h1:=gauss_cancel_prime_power p k f g hf h0
 rw [←map_pow] at h1
 exact (C_dvd_iff_dvd_coeff _ _).1 h1
theorem sevenK_factor:sevenK=(2:ℤ)^152*3^40:=by norm_num [sevenK]
theorem fixedK_gauss_cancel (f g:MvPolynomial σ ℤ)(h2:modP 2 f≠0)(h3:modP 3 f≠0)(h:C sevenK∣f*g):C sevenK∣g:=by
 letI : Fact (Nat.Prime 2):=⟨by decide⟩
 letI : Fact (Nat.Prime 3):=⟨by decide⟩
 have hco:= (C_dvd_iff_dvd_coeff _ _).1 h
 have hd2:∀m,(2:ℤ)^152∣(f*g).coeff m:=fun m=>dvd_trans (by rw [sevenK_factor];exact dvd_mul_right _ _) (hco m)
 have hd3:∀m,(3:ℤ)^40∣(f*g).coeff m:=fun m=>dvd_trans (by rw [sevenK_factor];exact dvd_mul_left _ _) (hco m)
 have ha:=gauss_coeff_power 2 152 f g h2 hd2
 have hb:=gauss_coeff_power 3 40 f g h3 hd3
 have hc:IsCoprime (2:ℤ) 3:=⟨-1,1,by norm_num⟩
 apply (C_dvd_iff_dvd_coeff _ _).2
 intro m
 rw [sevenK_factor]
 exact hc.pow_left.pow_right.mul_dvd (ha m) (hb m)
#print axioms fixedK_gauss_cancel
#print axioms constant_prime
#print axioms gauss_coeff_power
end AtlasD6SevenActual
