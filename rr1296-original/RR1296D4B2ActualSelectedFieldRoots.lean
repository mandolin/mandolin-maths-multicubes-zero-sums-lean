import RR1296D4B2ActualComplete137Witness
import RR1296D4B2ActualNumberFieldFourPoint
namespace RR1296D4B2ActualSelectedFieldRoots
open NumberField RR1296D4B2ActualNumberFieldRoots RR1296D4B2ActualRawWitnessReadback RR1296D4B2ActualRaw137FourBlocks RR1296D4B2ActualPiBasis AtlasSixBridge AtlasD6OrderBridge AtlasEmbed AtlasRaw137 D6Tag1DnormActual
open scoped NumberField
variable {F:Type*}[Field F][CharZero F][NumberField F]
noncomputable def actualSelectedT (z:Fin 4→𝓞 F)(k:Nat):F:=if h:k<4 then 2*algebraMap (𝓞 F) F (z ⟨k,h⟩)-1 else 0
lemma actualSelectedT_read (z:Fin 4→𝓞 F)(j:Fin 4):algebraMap (𝓞 F) F (z j)=(1+actualSelectedT z j.val)/2:=by simp [actualSelectedT,j.isLt]
lemma actualSelectedT_square (v:Fin 137→ℤ)(u i:F)(hu:u^3=2)(hi:i^2= -1)(z:Fin 4→𝓞 F)
 (hz:∀j,z j^2=z j+sigmaInt v j):∀k,actualSelectedT z k^2=evalWork (algebraMap ℚ F) u i hu hi ((normInputs (embed v)).2.1 k) := by
 intro k
 by_cases hk:k<4
 · let j:Fin 4:=⟨k,hk⟩
   have H:((algebraMap (𝓞 F) F) (z j))^2=(algebraMap (𝓞 F) F) (z j)+(sigmaInt v j:F):=by simpa only [map_pow,map_add,map_intCast] using congrArg (algebraMap (𝓞 F) F) (hz j)
   rw [show k=j.val from rfl,physSigma_eq]
   change actualSelectedT z j.val^2=evalWork (algebraMap ℚ F) u i hu hi (4*physSigma v j.val+1)
   rw [sigma_scalar v j]
   simp only [map_add,map_mul,map_ofNat,map_one,evalWork_scalar,map_intCast,actualSelectedT,j.isLt,↓reduceDIte]
   linear_combination 4*H
 · unfold actualSelectedT normInputs
   simp [hk,rawT,rawN,evalWork_scalar]
#print axioms actualSelectedT_square
#print axioms actualSelectedT_read
end RR1296D4B2ActualSelectedFieldRoots

