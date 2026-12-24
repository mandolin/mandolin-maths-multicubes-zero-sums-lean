import RR1296D4B2ActualResidueChiBinding
import RR1296D4B2ActualNuCenterTrace
namespace RR1296D4B2ActualNuResidue
open RR1296D4B2ActualResidueChiBinding RR1296D4B2ActualNuCenterTrace RR1296D4B2ActualNuRow RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualCenteredOrderBasis AtlasD6PhysicalPairLaw AtlasSixBridge AtlasMaskTensor AtlasEmbed AtlasD6NuCombine D6Tag1DnormActual Module
variable {O S K:Type*}[CommRing O][CommRing S][Field K][Algebra K S]
lemma actual_nu_modq (v:Fin 137→ℤ)(A X:TapeInt)(hA:Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j)))
 (f:O→+*S)(B:Basis (Fin 16×Fin 6) ℤ O)(Bq:Basis (Fin 16×Fin 6) K S)
 (hB:∀i,f (B i)=Bq i)(p:O)(z:Fin 4→O)(hP:∀i,B i=p^i.2.val*centerMon z i.1)(hp:p^6+2*p^3+2=0)
 (hz:∀j,z j^2=z j+sigmaInt v j)(h6:(6:K)≠0):
 ∃ n:ℤ,16*Nu v (centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (X j)))=(n:ℚ) ∧
 (n:K)=residueChi Bq (f (centerEval p z A)*f (centerEval p z X)) := by
  refine ⟨chi16 (centerConvInt (sigmaInt v) A X),actual_nu_center_conv v A X hA,?_⟩
  rw [actual_chi_cast f B Bq hB p z hP hp (sigmaInt v) hz _ h6,centerEval_mul p hp (sigmaInt v) z hz,map_mul]
#print axioms actual_nu_modq
end RR1296D4B2ActualNuResidue
