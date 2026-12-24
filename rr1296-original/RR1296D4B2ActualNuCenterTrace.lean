import RR1296D4B2ActualCenteredTrace
import RR1296D4B2ActualCenteredProduct
namespace RR1296D4B2ActualNuCenterTrace
open RR1296D4B2ActualNuRow RR1296D4B2ActualCenteredProduct RR1296D4B2ActualCenteredTrace RR1296D4B2ActualCenteredOrderBasis AtlasD6ActualIntegerNu AtlasD6PhysicalPairLaw AtlasD6NuCombine AtlasSixBridge AtlasMaskTensor AtlasEmbed D6Tag1DnormActual
open scoped BigOperators
lemma actual_Cphysical_int (v:Fin 137→ℤ):∃ a:TapeInt,Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (a j)) := by
  obtain ⟨a,ha,hC⟩:=C_center v
  have H:∀j,∃ x:Fin 6→ℤ,intEnc x=a j := ha
  choose A hA using H
  refine ⟨A,?_⟩
  rw [hC]
  simp_rw [hA]
lemma actual_nu_center_conv (v:Fin 137→ℤ)(A B:TapeInt)(hA:Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j))) :
 16*Nu v (centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (B j)))=(chi16 (centerConvInt (AtlasEmbed.sigmaInt v) A B):ℚ) := by
 apply actual_nu_row
 rw [hA,actual_centered_product]
lemma actual_nu_center_trace (v:Fin 137→ℤ)(A B:TapeInt)(hA:Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j))) :
 96*Nu v (centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (B j)))=((Matrix.trace (centerMat (AtlasEmbed.sigmaInt v) (centerConvInt (AtlasEmbed.sigmaInt v) A B)):ℤ):ℚ) := by
 rw [actual_center_trace,Int.cast_mul,Int.cast_ofNat]
 linear_combination 6*actual_nu_center_conv v A B hA
#print axioms actual_Cphysical_int
#print axioms actual_nu_center_conv
#print axioms actual_nu_center_trace
end RR1296D4B2ActualNuCenterTrace


