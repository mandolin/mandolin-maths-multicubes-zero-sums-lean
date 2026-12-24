import RR1296D4B2ActualNumberFieldRoots
import RR1296D4B2ActualCofactorAdjugate
import RR1296D4B2ActualPrincipalQExact
namespace RR1296D4B2ActualNumberFieldPrincipal
open AtlasD6PhysicalPairLaw RR1296D4B2ActualCenteredOrderBasis NumberField RR1296D4B2ActualNumberFieldBasis RR1296D4B2ActualNumberFieldCofactor RR1296D4B2ActualNumberFieldRoots RR1296D4B2ActualCofactorAdjugate RR1296D4B2ActualPrincipalQExact RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualIntegralAdjUnique RR1296D4B2ActualPiBasis AtlasD6OrderBridge AtlasSixBridge AtlasEmbed AtlasMaskTensor AtlasD6NuCombine D6Tag1DnormActual Module Matrix
open scoped NumberField
variable {F:Type*}[Field F][CharZero F][NumberField F]
lemma actual_numberfield_q_adjugate (v:Fin 137→ℤ)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)
 (ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi ((normInputs (embed v)).2.1 k))
 (B:Basis (Fin 16×Fin 6) ℤ (𝓞 F))(p:𝓞 F)(z:Fin 4→𝓞 F)(hB:∀j,B j=p^j.2.val*centerMon z j.1)
 (hp:algebraMap (𝓞 F) F p=piRoot u i)(hz:∀j,algebraMap (𝓞 F) F (z j)=(1+t j.val)/2)
 (q r:ℕ)(hq0:0<q)(hr0:0<r)(hr:rInt v=(r:ℤ))(Q R:Ideal (𝓞 F))(hq:(q:𝓞 F)∈Q)(hrm:(r:𝓞 F)∈R)(hcr:IsCoprime (q:ℤ) (r:ℤ))
 (hQ:Nat.card (𝓞 F⧸Q)=q)(hR:Nat.card (𝓞 F⧸R)=r)
 (hprincipal:Q*R=Ideal.span ({centerEval p z (UInteger v)}:Set (𝓞 F)))
 (hβ: centerEval p z (UInteger v)≠0)(A:TapeInt)
 (hA:Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j))):
 qphys v=(q:ℚ) ∧ B.equivFun (centerEval p z A)=(mulMat B (centerEval p z (UInteger v))).adjugate *ᵥ B.equivFun 1 := by
 have hN:=actual_numberfield_integral_norm v u i hu hi t ht B p z hB hp hz (actual_integral_pi_polynomial u i hu hi p hp) (actual_integral_center_polynomial v u i hu hi t ht z hz)
 have hidx:=two_prime_norm_index B q r Q R hq hrm hcr hQ hR (centerEval p z (UInteger v)) hprincipal (mul_right_injective₀ hβ)
 have hn:Algebra.norm ℤ (centerEval p z (UInteger v))≠0 := by
  intro H;rw [H,Int.natAbs_zero] at hidx
  exact (Nat.mul_pos hq0 hr0).ne' hidx.symm
 refine ⟨actual_q_from_norm_index v q r hr hr0 _ hN hidx,?_⟩
 rw [centerEval_repr B p z hB A]
 exact actual_Cphysical_adjugate v u i hu hi t ht A hA (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F) p z hp hz B hB hN hn
#print axioms actual_numberfield_q_adjugate
end RR1296D4B2ActualNumberFieldPrincipal

