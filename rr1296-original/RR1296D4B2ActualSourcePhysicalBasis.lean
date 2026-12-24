import RR1296D4B2ActualLCMScale
import RR1296D4B2MasterRawWeier
import RR1296D4B2GeneralIntegralBasisScale
namespace RR1296D4B2ActualSourcePhysicalBasis
open Matrix RR1296D4B2ActualLCMScale RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawWeier RR1296D4B2GeneralIntegralBasisScale
set_option maxHeartbeats 1500000
variable {n f:Nat}
def sourceT_int (B:Fin n→Fin 24→Raw)(W:Fin n→Nat)(j:Fin n)(c:Fin 24)(k:Fin 6):Int:=
 ((B j c k/(W j:ℚ))*(sourceLCM B W c:ℚ)).num
lemma sourceT_int_exact (B:Fin n→Fin 24→Raw)(W:Fin n→Nat)(j:Fin n)(c:Fin 24)(k:Fin 6):
 (sourceT_int B W j c k:ℚ)=(B j c k/(W j:ℚ))*(sourceLCM B W c:ℚ):=by
 obtain ⟨z,hz⟩:=sourceLCM_integral B W j c k
 unfold sourceT_int
 rw [←hz]
 simp
def WNat (m:Fin n→Nat×Nat)(j:Fin n):Nat:=2^(m j).1*32^(m j).2
lemma WNat_ne_zero (m:Fin n→Nat×Nat)(j:Fin n):WNat m j≠0:=by unfold WNat;positivity
variable {K:Type*}[Field K][CharZero K]
lemma WNat_cast (m:Fin n→Nat×Nat)(j:Fin n):(WNat m j:K)=sourceW m j:=by simp [WNat,sourceW]
lemma sourceT_scaled_field (u i:K)(B:Fin n→Fin 24→Raw)(m:Fin n→Nat×Nat)(j:Fin n)(c:Fin 24):
 emb u i (fun k=>(sourceT_int B (WNat m) j c k:ℚ))=
 emb u i (B j c)*(sourceLCM B (WNat m) c:K)/sourceW m j:=by
 have E:(fun k=>(sourceT_int B (WNat m) j c k:ℚ))=rawScale ((sourceLCM B (WNat m) c:ℚ)/WNat m j) (B j c):=by
  funext k
  rw [sourceT_int_exact]
  simp [rawScale,div_eq_mul_inv]
  ring
 rw [E,emb_scale_rat,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,WNat_cast]
 ring
noncomputable def rawBasisEval (u i:K)(B:Fin n→Fin 24→Raw):Matrix (Fin n) (Fin 24) K:=fun j c=>emb u i (B j c)
noncomputable def intBasisEval (u i:K)(B:Fin n→Fin 24→Raw)(m:Fin n→Nat×Nat):Matrix (Fin n) (Fin 24) K:=fun j c=>emb u i (fun k=>(sourceT_int B (WNat m) j c k:ℚ))
lemma sourceT_actual_kernel (u i:K)(m:Fin n→Nat×Nat)(rs:Fin f→K)(F:Matrix (Fin f) (Fin n) K)
 (B:Fin n→Fin 24→Raw)(h:F*rawBasisEval u i B=0):
 integralF m rs F*intBasisEval u i B m=0:=by
 have H:intBasisEval u i B m=
  integralB m (fun c=>(sourceLCM B (WNat m) c:K)) (rawBasisEval u i B):=by
  ext j c;exact sourceT_scaled_field u i B m j c
 rw [H]
 exact integral_source_kernel m (by norm_num) rs _ F _ h
#print axioms sourceT_int_exact
#print axioms sourceT_scaled_field
#print axioms sourceT_actual_kernel
end RR1296D4B2ActualSourcePhysicalBasis



