import RR1296D4B2ActualNumberFieldBasis
import RR1296D4B2ActualCofactorNormClosed
namespace RR1296D4B2ActualNumberFieldCofactor
open NumberField RR1296D4B2ActualNumberFieldBasis RR1296D4B2ActualCofactorNormClosed RR1296D4B2ActualNormTransfer RR1296D4B2ActualNormIntegralTransfer RR1296D4B2ActualIntegralAdjUnique RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualPiBasis AtlasD6CubicFirst AtlasD6PhysicalN AtlasD6TowerRecursion AtlasD6OrderBridge AtlasSixBridge AtlasEmbed AtlasMaskTensor AtlasD6NuCombine D6Tag1DnormActual Module Matrix
open scoped NumberField
variable {F:Type*}[Field F][CharZero F][NumberField F]
lemma actual_numberfield_U_read (v:Fin 137→ℤ)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)
 (ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi ((normInputs (embed v)).2.1 k))
 (B:Basis (Fin 16×Fin 6) ℤ (𝓞 F))(p:𝓞 F)(z:Fin 4→𝓞 F)(hB:∀j,B j=p^j.2.val*centerMon z j.1)
 (hp:algebraMap (𝓞 F) F p=piRoot u i)(hz:∀j,algebraMap (𝓞 F) F (z j)=(1+t j.val)/2):
 actualTowerEquivFromIntegral (normInputs (embed v)).2.1 u i hu hi t ht B p z hB hp hz (actualPackedU (embed v) bc bu bi bu_cube bi_square)=algebraMap (𝓞 F) F (centerEval p z (UInteger v)) := by
 let e:=actualTowerEquivFromIntegral (normInputs (embed v)).2.1 u i hu hi t ht B p z hB hp hz
 let read:= (packFour (normInputs (embed v)).2.1 fBase).read
 change e (read (fun j=>enc ((AtlasRaw137.exactStart (embed v)).U j)))=_
 have H: (fun j:Fin 16=>enc ((AtlasRaw137.exactStart (embed v)).U j))=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (UInteger v j)) := funext (encodeU_center v)
 exact (congrArg (fun A=>e (read A)) H).trans (actualTowerEquivFromIntegral_read (normInputs (embed v)).2.1 u i hu hi t ht B p z hB hp hz (UInteger v))
lemma actual_numberfield_integral_norm (v:Fin 137→ℤ)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)
 (ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi ((normInputs (embed v)).2.1 k))
 (B:Basis (Fin 16×Fin 6) ℤ (𝓞 F))(p:𝓞 F)(z:Fin 4→𝓞 F)(hB:∀j,B j=p^j.2.val*centerMon z j.1)
 (hp:algebraMap (𝓞 F) F p=piRoot u i)(hz:∀j,algebraMap (𝓞 F) F (z j)=(1+t j.val)/2)
 (hpp:p^6+2*p^3+2=0)(hzz:∀j,z j^2=z j+sigmaInt v j):
 ((Algebra.norm ℤ (centerEval p z (UInteger v)):ℤ):ℚ)=(AtlasRaw137.exactStart (embed v)).r*AtlasSix.rOf (actualOut (embed v)) := by
 let e:=actualTowerEquivFromIntegral (normInputs (embed v)).2.1 u i hu hi t ht B p z hB hp hz
 have he:=actual_numberfield_U_read v u i hu hi t ht B p z hB hp hz
 have H1:=actual_center_norm_integral_transfer (algebraMap (𝓞 F) F) B (actualRationalBasis B) (fun j=>(actualRationalBasis_apply B j).symm) p z hB hpp (sigmaInt v) hzz (UInteger v)
 exact H1.trans (actual_tower_norm_transfer (embed v) e _ he)
#print axioms actual_numberfield_U_read
#print axioms actual_numberfield_integral_norm
end RR1296D4B2ActualNumberFieldCofactor
