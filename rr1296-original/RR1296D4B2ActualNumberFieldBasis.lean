import RR1296D4B2ActualTowerEquiv
import RR1296D4B2ActualIntegralCProduct
import Mathlib.NumberTheory.NumberField.Basic
namespace RR1296D4B2ActualNumberFieldBasis
open NumberField RR1296D4B2ActualTowerEquiv RR1296D4B2ActualTowerRank96 RR1296D4B2ActualTowerFourRead RR1296D4B2ActualRootIntegerEval RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualIntegralCProduct RR1296D4B2ActualPiBasis AtlasD6CubicFirst AtlasD6TowerRecursion AtlasD6OrderBridge AtlasSixBridge AtlasMaskTensor D6Tag1DnormActual Module
open scoped NumberField nonZeroDivisors
variable {F:Type*}[Field F][CharZero F][NumberField F]
noncomputable def actualRationalBasis (B:Basis (Fin 16×Fin 6) ℤ (𝓞 F)):Basis (Fin 16×Fin 6) ℚ F := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) F B
lemma actualRationalBasis_apply (B:Basis (Fin 16×Fin 6) ℤ (𝓞 F))(j:Fin 16×Fin 6): actualRationalBasis B j=algebraMap (𝓞 F) F (B j) := Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) F B j
lemma actualRationalBasis_monomial (B:Basis (Fin 16×Fin 6) ℤ (𝓞 F))(p:𝓞 F)(z:Fin 4→𝓞 F)(hB:∀j,B j=p^j.2.val*centerMon z j.1)(u i:F)(t:Nat→F)
 (hp:algebraMap (𝓞 F) F p=piRoot u i)(hz:∀j,algebraMap (𝓞 F) F (z j)=(1+t j.val)/2):∀j,actualRationalBasis B j=(piRoot u i)^j.2.val*centerMon (fun k=>(1+t k.val)/2) j.1 := by
 intro j
 rw [actualRationalBasis_apply,hB,map_mul,map_pow,hp]
 simp [centerMon,centerBits,map_prod,map_pow,hz]
noncomputable def actualTowerEquivFromIntegral (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k))
 (B:Basis (Fin 16×Fin 6) ℤ (𝓞 F))(p:𝓞 F)(z:Fin 4→𝓞 F)(hB:∀j,B j=p^j.2.val*centerMon z j.1)
 (hp:algebraMap (𝓞 F) F p=piRoot u i)(hz:∀j,algebraMap (𝓞 F) F (z j)=(1+t j.val)/2):T4 d ≃ₐ[ℚ] F := actualTowerEquiv d u i hu hi t ht (actualRationalBasis B) (actualRationalBasis_monomial B p z hB u i t hp hz)
lemma actualTowerEquivFromIntegral_read (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k))
 (B:Basis (Fin 16×Fin 6) ℤ (𝓞 F))(p:𝓞 F)(z:Fin 4→𝓞 F)(hB:∀j,B j=p^j.2.val*centerMon z j.1)
 (hp:algebraMap (𝓞 F) F p=piRoot u i)(hz:∀j,algebraMap (𝓞 F) F (z j)=(1+t j.val)/2)(A:TapeInt):
 actualTowerEquivFromIntegral d u i hu hi t ht B p z hB hp hz ((packFour d fBase).read (centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j))))=algebraMap (𝓞 F) F (centerEval p z A) := by
 change g4 d u i hu hi t ht ((packFour d fBase).read (centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j))))=_
 rw [g4_read,actual_root_centered_integer_eval,map_centerEval,hp]
 simp_rw [hz]
#print axioms actualRationalBasis_apply
#print axioms actualTowerEquivFromIntegral_read
end RR1296D4B2ActualNumberFieldBasis
