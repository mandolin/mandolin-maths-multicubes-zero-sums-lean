import RR1296D4B2ActualCofactorAdjugate
import RR1296D4B2ActualNormTransfer
import RR1296D4B2ActualNormIntegralTransfer
namespace RR1296D4B2ActualCofactorNormClosed
open RR1296D4B2ActualCofactorAdjugate RR1296D4B2ActualNormTransfer RR1296D4B2ActualNormIntegralTransfer RR1296D4B2ActualIntegralAdjUnique RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualPiBasis AtlasD6OrderBridge AtlasSixBridge AtlasEmbed AtlasD6NuCombine AtlasMaskTensor D6Tag1DnormActual AtlasD6CubicFirst AtlasD6PhysicalN Module Matrix
variable {K O:Type*}[Field K][CharZero K][CommRing O]
set_option maxHeartbeats 1000000 in
lemma actual_Cphysical_adjugate_from_tower (v:Fin 137→ℤ)(u i:K)(hu:u^3=2)(hi:i^2= -1)(t:Nat→K)
 (ht:∀k,t k^2=evalWork (algebraMap ℚ K) u i hu hi ((normInputs (embed v)).2.1 k))(A:TapeInt)
 (hA:Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j)))
 (f:O→+*K)(hf:Function.Injective f)(p:O)(z:Fin 4→O)(hp:f p=piRoot u i)(hz:∀j,f (z j)=(1+t j.val)/2)
 (B:Basis (Fin 16×Fin 6) ℤ O)(Bq:Basis (Fin 16×Fin 6) ℚ K)(hB:∀j,B j=p^j.2.val*centerMon z j.1)
 (hBq:∀j,f (B j)=Bq j)(hpp:p^6+2*p^3+2=0)(hs:∀j,z j^2=z j+sigmaInt v j)
 (e:_ ≃ₐ[ℚ]K)(he:e (actualPackedU (embed v) bc bu bi bu_cube bi_square)=f (centerEval p z (UInteger v)))
 (hn:(AtlasRaw137.exactStart (embed v)).r*AtlasSix.rOf (actualOut (embed v))≠0):
 (fun j:Fin 16×Fin 6=> A j.1 j.2)=(mulMat B (centerEval p z (UInteger v))).adjugate *ᵥ B.equivFun 1 := by
  have H1:=actual_center_norm_integral_transfer f B Bq hBq p z hB hpp (sigmaInt v) hs (UInteger v)
  have H2:=actual_tower_norm_transfer (embed v) e (f (centerEval p z (UInteger v))) he
  have H:=H1.trans H2
  refine actual_Cphysical_adjugate v u i hu hi t ht A hA f hf p z hp hz B hB H ?_
  intro h
  rw [h,Int.cast_zero] at H
  exact hn H.symm
#print axioms actual_Cphysical_adjugate_from_tower
end RR1296D4B2ActualCofactorNormClosed


