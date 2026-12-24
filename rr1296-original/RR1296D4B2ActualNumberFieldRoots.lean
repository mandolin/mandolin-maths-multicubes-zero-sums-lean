import RR1296D4B2ActualNumberFieldCofactor
namespace RR1296D4B2ActualNumberFieldRoots
open NumberField RR1296D4B2ActualPiBasis AtlasSixBridge AtlasD6OrderBridge AtlasEmbed AtlasRaw137 D6Tag1DnormActual
open scoped NumberField
variable {F:Type*}[Field F][CharZero F][NumberField F]
lemma actual_pi_polynomial (u i:F)(hu:u^3=2)(hi:i^2= -1): (piRoot u i)^6+2*(piRoot u i)^3+2=0 := by
 obtain ⟨_,h3,_,_⟩:=pi_power_identities u i hu hi
 rw [show (piRoot u i)^6=((piRoot u i)^3)^2 by ring,h3]
 linear_combination hi
lemma actual_integral_pi_polynomial (u i:F)(hu:u^3=2)(hi:i^2= -1)(p:𝓞 F)(hp:algebraMap (𝓞 F) F p=piRoot u i):p^6+2*p^3+2=0 := by
 apply IsFractionRing.injective (𝓞 F) F
 simp only [map_add,map_mul,map_pow,map_ofNat,map_zero,hp]
 exact actual_pi_polynomial u i hu hi
lemma sigma_scalar (v:Fin 137→ℤ)(j:Fin 4):physSigma v j.val=scalar (sigmaInt v j:ℚ) := by
 unfold physSigma rawT rawN
 simp only [j.isLt,↓reduceDIte,r_exact]
 change scalar ((rawDelta (embed v) (rInt v:ℚ) j-1)/4)=_
 rw [sigma_exact]
 congr 1;ring
lemma actual_root_square_sigma (v:Fin 137→ℤ)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)
 (ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi ((normInputs (embed v)).2.1 k))(j:Fin 4):t j.val^2=4*(sigmaInt v j:F)+1 := by
 have H:=ht j.val
 rw [physSigma_eq] at H
 change t j.val^2=evalWork (algebraMap ℚ F) u i hu hi (4*physSigma v j.val+1) at H
 rw [sigma_scalar v j] at H
 simpa only [map_add,map_mul,map_ofNat,map_one,evalWork_scalar,map_intCast] using H
lemma actual_integral_center_polynomial (v:Fin 137→ℤ)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)
 (ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi ((normInputs (embed v)).2.1 k))(z:Fin 4→𝓞 F)
 (hz:∀j,algebraMap (𝓞 F) F (z j)=(1+t j.val)/2):∀j,z j^2=z j+sigmaInt v j := by
 intro j
 apply IsFractionRing.injective (𝓞 F) F
 simp only [map_add,map_pow,map_intCast,hz]
 have H:=actual_root_square_sigma v u i hu hi t ht j
 linear_combination H/4
#print axioms actual_integral_pi_polynomial
#print axioms actual_integral_center_polynomial
end RR1296D4B2ActualNumberFieldRoots

