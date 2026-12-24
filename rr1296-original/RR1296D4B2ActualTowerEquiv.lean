import RR1296D4B2ActualTowerRank96
import RR1296D4B2ActualCenteredOrderBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace RR1296D4B2ActualTowerEquiv
open RR1296D4B2ActualTowerRank96 RR1296D4B2ActualTowerFourRead RR1296D4B2ActualRootIntegerEval RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualCenteredOrderBasis RR1296D4B2ActualPiOrderMul RR1296D4B2ActualPiBasis AtlasD6OrderBridge AtlasD6CubicFirst AtlasD6TowerRecursion AtlasSixBridge AtlasMaskTensor D6Tag1DnormActual Module
variable {F:Type*}[Field F][CharZero F]
lemma centerEval_single (p:F)(z:Fin 4→F)(j:Fin 16×Fin 6):centerEval p z (centerUnit j)=p^j.2.val*centerMon z j.1 := by
 rcases j with ⟨j,k⟩
 unfold centerEval
 rw [Finset.sum_eq_single j]
 · unfold piEval centerUnit
   rw [Finset.sum_eq_single k]
   · simp
   · intro l _ h; simp [h]
   · simp
 · intro l _ h
   have H:centerUnit (j,k) l=0 := by funext i;simp [centerUnit,h]
   simp [H,piEval]
 · simp
noncomputable def g4Alg (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k)):T4 d→ₐ[ℚ]F where
 toRingHom:=g4 d u i hu hi t ht
 commutes' x:= DFunLike.congr_fun (Subsingleton.elim ((g4 d u i hu hi t ht).comp (algebraMap ℚ (T4 d))) (algebraMap ℚ F)) x
lemma g4Alg_basis_preimage (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k))
 (B:Basis (Fin 16×Fin 6) ℚ F)(hB:∀j,B j=(piRoot u i)^j.2.val*centerMon (fun k=>(1+t k.val)/2) j.1)(j:Fin 16×Fin 6):
 ∃ y:T4 d, g4Alg d u i hu hi t ht y=B j := by
  refine ⟨(packFour d fBase).read (centerEmbed (scalar (1/2:ℚ)) 4 (fun k=>intEnc (centerUnit j k))),?_⟩
  change g4 d u i hu hi t ht ((packFour d fBase).read (centerEmbed (scalar (1/2:ℚ)) 4 (fun k=>intEnc (centerUnit j k))))=_
  rw [g4_read,actual_root_centered_integer_eval,centerEval_single,hB]
lemma g4Alg_surj (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k))
 (B:Basis (Fin 16×Fin 6) ℚ F)(hB:∀j,B j=(piRoot u i)^j.2.val*centerMon (fun k=>(1+t k.val)/2) j.1):
 Function.Surjective (g4Alg d u i hu hi t ht) := by
  choose y hy using g4Alg_basis_preimage d u i hu hi t ht B hB
  intro x
  refine ⟨∑ j,B.repr x j • y j,?_⟩
  rw [map_sum]
  simp_rw [map_smul,hy]
  exact B.sum_repr x
lemma g4Alg_bij (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k))
 (B:Basis (Fin 16×Fin 6) ℚ F)(hB:∀j,B j=(piRoot u i)^j.2.val*centerMon (fun k=>(1+t k.val)/2) j.1):
 Function.Bijective (g4Alg d u i hu hi t ht) := by
  letI:=Module.finite_of_finrank_pos (R:=ℚ) (M:=T4 d) (by rw [tower4_rank];norm_num)
  letI:=Module.Finite.of_basis B
  have H:Module.finrank ℚ (T4 d)=Module.finrank ℚ F := by rw [tower4_rank,Module.finrank_eq_card_basis B];norm_num
  have hs:=g4Alg_surj d u i hu hi t ht B hB
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank H (f:=(g4Alg d u i hu hi t ht).toLinearMap)).mpr hs,hs⟩
noncomputable def actualTowerEquiv (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k))
 (B:Basis (Fin 16×Fin 6) ℚ F)(hB:∀j,B j=(piRoot u i)^j.2.val*centerMon (fun k=>(1+t k.val)/2) j.1):T4 d ≃ₐ[ℚ] F := AlgEquiv.ofBijective (g4Alg d u i hu hi t ht) (g4Alg_bij d u i hu hi t ht B hB)
#print axioms g4Alg_surj
#print axioms actualTowerEquiv
end RR1296D4B2ActualTowerEquiv
