import RR1296D4B2ActualIntegralCProduct
import RR1296D4B2ActualIntegralAdjUnique
import RR1296D4B2ActualCenteredOrderBasis
namespace RR1296D4B2ActualCofactorAdjugate
open RR1296D4B2ActualIntegralCProduct RR1296D4B2ActualIntegralAdjUnique RR1296D4B2ActualCenteredOrderBasis RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualPiBasis AtlasD6OrderBridge AtlasSixBridge AtlasEmbed AtlasD6NuCombine AtlasMaskTensor D6Tag1DnormActual Module Matrix
variable {K O:Type*}[Field K][CharZero K][CommRing O]
lemma actual_Cphysical_adjugate (v:Fin 137→ℤ)(u i:K)(hu:u^3=2)(hi:i^2= -1)(t:Nat→K)
 (ht:∀k,t k^2=evalWork (algebraMap ℚ K) u i hu hi ((normInputs (embed v)).2.1 k))(A:TapeInt)
 (hA:Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j)))
 (f:O→+*K)(hf:Function.Injective f)(p:O)(z:Fin 4→O)(hp:f p=piRoot u i)(hz:∀j,f (z j)=(1+t j.val)/2)
 (B:Basis (Fin 16×Fin 6) ℤ O)(hB:∀j,B j=p^j.2.val*centerMon z j.1)
 (hN:((Algebra.norm ℤ (centerEval p z (UInteger v)):ℤ):ℚ)=(AtlasRaw137.exactStart (embed v)).r*AtlasSix.rOf (actualOut (embed v)))
 (hn:Algebra.norm ℤ (centerEval p z (UInteger v))≠0):
 (fun j:Fin 16×Fin 6=> A j.1 j.2)=(mulMat B (centerEval p z (UInteger v))).adjugate *ᵥ B.equivFun 1 := by
  let x:=centerEval p z (UInteger v)
  let C:=centerEval p z A
  have H:x*C=(Algebra.norm ℤ x:O) := by
    apply hf
    unfold x C
    rw [map_mul,map_centerEval,map_centerEval,hp]
    simp_rw [hz]
    rw [actual_integral_C_product_field v u i hu hi t ht A hA,←hN,map_intCast,map_intCast]
  rw [←centerEval_repr B p z hB A]
  exact actual_C_is_adjugate_one B x C hn H
#print axioms actual_Cphysical_adjugate
end RR1296D4B2ActualCofactorAdjugate

