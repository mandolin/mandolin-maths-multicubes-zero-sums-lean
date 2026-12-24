import CleanD6ActualTowerRead
import D6ActualTwoTrueSrem
import D6ActualExtraV3
set_option linter.all false
namespace D6ActualJbase
open Polynomial GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {A B : Type*} [Field A] [CharZero A] [CommRing B]
theorem tapePoly_natDegree_cap (n : Nat) (f : Nat→A) : (tapePoly n f).natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [tapePoly_coeff]
  simp [truncated,show ¬k≤n by omega]
noncomputable def actualSpectralU (r : A) (f : Fin 4→Fact A) : A[X] :=
  tapePoly 81 (fun n=>tot r (newtonReg r (trace4 r f) n))
noncomputable def actualSpectralW (r : A) (f : Fin 4→Fact A) (j : Fin 4) (k : Nat) : A[X] :=
  tapePoly 80 (physicalExtraShift r f (shAt j k))
noncomputable def actualSpectralE1 (r : A) (f : Fin 4→Fact A) (j : Fin 4) : A[X] :=
  let W := fun m=>physicalExtraShift r f (shAt j m)
  actualSremTrue (W 1) (W 1) (W 0) (W 2) (fun n=>tot r (newtonReg r (trace4 r f) n))
noncomputable def actualSpectralE2 (r : A) (f : Fin 4→Fact A) (j : Fin 4) : A[X] :=
  let W := fun m=>physicalExtraShift r f (shAt j m)
  actualSremTrue (W 1) (W 2) (W 0) (W 3) (fun n=>tot r (newtonReg r (trace4 r f) n))
theorem actualSpectralW3 (r : A) (f : Fin 4→Fact A) (j : Fin 4) :
    actualSpectralW r f j 3=C (f j).c*actualSpectralW r f j 2-
      C (r*(f j).B)*actualSpectralW r f j 1+C (r*(f j).a)*actualSpectralW r f j 0 := by
  ext k
  simp only [actualSpectralW,coeff_add,coeff_sub,coeff_C_mul,tapePoly_coeff,truncated]
  by_cases hk : k≤80
  · simp only [if_pos hk]
    exact physical_extra_v3_recurrence r f j k
  · simp [hk]
theorem physicalEv_add_actual (φ : A→+*B) (k c : B) (n : Nat) (p q : A[X]) :
    physicalEv φ k c n (p+q)=physicalEv φ k c n p+physicalEv φ k c n q := by
  unfold physicalEv
  rw [Polynomial.homogenize_add,map_add]
theorem physicalEv_scale_actual (φ : A→+*B) (k c : B) {n : Nat} (a : A) (p : A[X]) (hp : p.natDegree≤n) :
    physicalEv φ k c n (C a*p)=φ a*physicalEv φ k c n p := by
  have hc : physicalEv φ k c 0 (C a)=φ a := by simp [physicalEv,Polynomial.homogenize_C]
  have H := physicalEv_mul φ k c (a:=0) (b:=n) (C a) p (by simp) hp
  simpa [hc] using H
attribute [local irreducible] tapePoly physicalExtraShift physicalEv
set_option maxRecDepth 4096 in
theorem actualSpectralHomogeneous (φ : A→+*B) (k c : B) (r : A) (f : Fin 4→Fact A) (j : Fin 4) :
    let U := physicalEv φ k c 81 (actualSpectralU r f)
    let W := fun m=>physicalEv φ k c 80 (actualSpectralW r f j m)
    let E1 := physicalEv φ k c 79 (actualSpectralE1 r f j)
    let E2 := physicalEv φ k c 79 (actualSpectralE2 r f j)
    W 1*W 1-W 0*W 2=U*E1 ∧ W 1*W 2-W 0*W 3=U*E2 ∧
    W 3=φ (f j).c*W 2-φ (r*(f j).B)*W 1+φ (r*(f j).a)*W 0 := by
  have hb (m : Nat) : (actualSpectralW r f j m).natDegree≤80 := tapePoly_natDegree_cap _ _
  have hu : (actualSpectralU r f).natDegree≤81 := tapePoly_natDegree_cap _ _
  have h1 : (actualSpectralE1 r f j).natDegree≤79 := tapePoly_natDegree_cap _ _
  have h2 : (actualSpectralE2 r f j).natDegree≤79 := tapePoly_natDegree_cap _ _
  have ht := actual_two_srem_quotients r f j
  have he := physicalEv_extra φ k c _ _ _ _ _ _ _ (hb 0) (hb 1) (hb 2) (hb 3) hu h1 h2 ht.1 ht.2
  refine ⟨he.1,he.2,?_⟩
  dsimp only
  rw [actualSpectralW3,physicalEv_add_actual,physicalEv_sub]
  rw [physicalEv_scale_actual φ k c _ _ (hb 2),physicalEv_scale_actual φ k c _ _ (hb 1),
      physicalEv_scale_actual φ k c _ _ (hb 0)]
#print axioms actualSpectralHomogeneous
end D6ActualJbase



