import D6ActualActive
import Mathlib.LinearAlgebra.Matrix.Adjugate
open Polynomial Matrix
namespace D6ActualVmat
variable {K ι : Type*} [CommRing K] [Fintype ι]
noncomputable def V (D z : K[X]) (m : ι→Nat×Nat) :
    Matrix (Fin D.natDegree) ι K := fun k i => ((X^(m i).1*z^(m i).2)%ₘ D).coeff k.val
theorem actual_vmat_coeff (D z : K[X]) (hD : D.Monic) (m : ι→Nat×Nat)
    (c : ι→K) (k : Fin D.natDegree) :
    (V D z m *ᵥ c) k =
      (((∑ i,C (c i)*X^(m i).1*z^(m i).2)%ₘ D).coeff k.val) := by
  classical
  let l := (AdjoinRoot.modByMonicHom hD).comp (AdjoinRoot.mkₐ D).toLinearMap
  have hr (p : K[X]) : l p=p%ₘ D := AdjoinRoot.modByMonicHom_mk hD p
  rw [←hr,map_sum,finsetSum_coeff]
  unfold V Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro i _
  have ht : C (c i)*X^(m i).1*z^(m i).2=c i • (X^(m i).1*z^(m i).2) := by
    simp [smul_eq_C_mul,mul_assoc]
  change _ = (l (C (c i)*X^(m i).1*z^(m i).2)).coeff k.val
  rw [ht,map_smul,hr,smul_eq_C_mul,coeff_C_mul,mul_comm]
#print axioms actual_vmat_coeff
end D6ActualVmat

namespace D6ActualVmat
open Polynomial Matrix
variable {K ι : Type*} [CommRing K] [Nontrivial K] [Fintype ι]
noncomputable def actualU (D : K[X]) (u : Fin D.natDegree→K) : K[X] :=
  ∑ j, C (u j)*X^j.val
theorem actual_U_low (D : K[X]) (u : Fin D.natDegree→K) (k : Fin D.natDegree) :
    (actualU D u).coeff k.val=u k := by
  classical
  unfold actualU
  rw [finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    have h : k.val ≠ j.val := fun e => hj (Fin.ext e.symm)
    simp [h,Ne.symm h]
  · simp
theorem actual_U_high (D : K[X]) (u : Fin D.natDegree→K) (k : Nat) (hk : D.natDegree≤k) :
    (actualU D u).coeff k=0 := by
  classical
  unfold actualU
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  have h : j.val≠k := by omega
  simp [coeff_C_mul,coeff_X_pow,h,Ne.symm h]
theorem actual_fourU_block (D z : K[X]) (hD : D.Monic) (m : ι→Nat×Nat)
    (c : ι→K) (q : K) (u : Fin D.natDegree→K)
    (hv : ∀ j,(V D z m *ᵥ c) j=q*u j) :
    (∑ i,C (c i)*X^(m i).1*z^(m i).2)%ₘ D=C q*actualU D u := by
  ext k
  rw [coeff_C_mul]
  by_cases h : k<D.natDegree
  · let j : Fin D.natDegree := ⟨k,h⟩
    change _=q*(actualU D u).coeff j.val
    rw [actual_U_low]
    exact (actual_vmat_coeff D z hD m c j).symm.trans (hv j)
  · rw [actual_U_high D u k (Nat.le_of_not_gt h),mul_zero]
    apply coeff_eq_zero_of_degree_lt
    exact (degree_modByMonic_lt _ hD).trans_le ((degree_le_natDegree).trans (by exact_mod_cast Nat.le_of_not_gt h))
#print axioms actual_fourU_block
end D6ActualVmat


namespace D6ActualVmat
open Polynomial Matrix
variable {K ι : Type*} [CommRing K] [Nontrivial K] [Fintype ι]
def width (j : Fin 4) : Nat := if j.val<2 then 3 else 6
def base (j : Fin 4) : Nat := if j.val<2 then 3*j.val else 6*(j.val-1)
def row (j : Fin 4) (k : Fin (width j)) : Fin 18 :=
  ⟨base j+k.val,by
     have hk:=k.isLt
     fin_cases j <;> simp [base,width] at hk ⊢ <;> omega⟩
theorem row_bijective : Function.Bijective (fun p : (j : Fin 4) × Fin (width j) => row p.1 p.2) := by decide
noncomputable def stacked (D z : Fin 4→K[X]) (hdeg : ∀ j,(D j).natDegree=width j)
    (m : ι→Nat×Nat) : Matrix ((j : Fin 4) × Fin (width j)) ι K :=
  fun p i => V (D p.1) (z p.1) m (Fin.cast (hdeg p.1).symm p.2) i
theorem actual_U_ordered_four (D z : Fin 4→K[X]) (hdeg : ∀ j,(D j).natDegree=width j)
    (hm : ∀j,(D j).Monic) (m : ι→Nat×Nat) (a : ι→K) (q : K) (u : Fin 18→K)
    (h : ∀ j k, (stacked D z hdeg m *ᵥ a) ⟨j,k⟩=q*u (row j k)) (j : Fin 4) :
    (∑ i,C (a i)*X^(m i).1*(z j)^(m i).2)%ₘ (D j)=
      C q*actualU (D j) (fun k=>u (row j (Fin.cast (hdeg j) k))) := by
  apply actual_fourU_block _ _ (hm j)
  intro k
  exact h j (Fin.cast (hdeg j) k)
#print axioms row_bijective
#print axioms actual_U_ordered_four
end D6ActualVmat

set_option linter.all false
namespace D6Tag1RealCenteredKernel
open Matrix
variable {K ι ρ : Type*} [CommRing K] [Fintype ι] [DecidableEq ι] [Fintype ρ]
def projected (M : Matrix ι ι K) (F : Matrix ι ρ K) : Matrix ι (ι ⊕ ρ) K :=
 fun i => Sum.elim (M i) (F i)
def raw (M : Matrix ι ι K) (F : Matrix ι ρ K) (b : ρ→K) : ι ⊕ ρ→K :=
 Sum.elim (-(M.adjugate *ᵥ (F *ᵥ b))) (M.det•b)
theorem actual_projected_mulVec (M : Matrix ι ι K) (F : Matrix ι ρ K) (x : ι→K) (y : ρ→K) :
    projected M F *ᵥ Sum.elim x y = M *ᵥ x+F *ᵥ y := by
  funext i
  simp only [mulVec,Pi.add_apply,dotProduct,projected,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
theorem actual_centered_rows (M : Matrix ι ι K) (F : Matrix ι ρ K)
    (b : ρ→K) (q : K) (δ : ι ⊕ ρ→K) :
    projected M F *ᵥ (raw M F b+q•δ) = q•(projected M F *ᵥ δ) := by
  have hz : projected M F *ᵥ raw M F b=0 := by
    unfold raw
    rw [actual_projected_mulVec,Matrix.mulVec_neg,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
      Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,neg_add_cancel]
  rw [Matrix.mulVec_add,hz,zero_add,Matrix.mulVec_smul]
#print axioms actual_projected_mulVec
#print axioms actual_centered_rows
end D6Tag1RealCenteredKernel

namespace D6ActualProjectedTagOne
open Polynomial Matrix D6ActualVmat D6Tag1RealCenteredKernel
variable {K : Type*} [CommRing K] [Nontrivial K]
def rawCol : Fin 18 ⊕ Fin 6 → Fin 24
  | .inl i=> ⟨i.val,by omega⟩
  | .inr i=> ⟨18+i.val,by omega⟩
theorem rawCol_bij : Function.Bijective rawCol := by decide
noncomputable def col := Equiv.ofBijective rawCol rawCol_bij
noncomputable def rowE := Equiv.ofBijective (fun p : (j : Fin 4) × Fin (width j) => row p.1 p.2) row_bijective
noncomputable def physical (D z : Fin 4→K[X]) (hdeg : ∀ j,(D j).natDegree=width j)
    (m : Fin 30→Nat×Nat) (b : Matrix (Fin 30) (Fin 24) K) : Matrix (Fin 18) (Fin 24) K :=
  fun j k=> (stacked D z hdeg m * b) (rowE.symm j) k
noncomputable def left18 (V0 : Matrix (Fin 18) (Fin 24) K) : Matrix (Fin 18) (Fin 18) K :=
  fun i j=>V0 i (col (.inl j))
noncomputable def right6 (V0 : Matrix (Fin 18) (Fin 24) K) : Matrix (Fin 18) (Fin 6) K :=
  fun i j=>V0 i (col (.inr j))
noncomputable def viaCol (x : Fin 18 ⊕ Fin 6→K) : Fin 24→K := fun j=>x (col.symm j)
theorem column_transport (V0 : Matrix (Fin 18) (Fin 24) K) (x : Fin 18 ⊕ Fin 6→K) (i : Fin 18) :
    (V0 *ᵥ viaCol x) i=(projected (left18 V0) (right6 V0) *ᵥ x) i := by
  classical
  calc
    _ = ∑j : Fin 18 ⊕ Fin 6,V0 i (col j)*viaCol x (col j) := by
      unfold Matrix.mulVec dotProduct
      exact (Equiv.sum_comp col (fun j=>V0 i j*viaCol x j)).symm
    _ = _ := by
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_congr rfl
      intro j _
      have hj : viaCol x (col j)=x j := by simp [viaCol]
      rw [hj]
      cases j <;> rfl
theorem actual_tag1_centered_four_U (D z : Fin 4→K[X]) (hdeg : ∀ j,(D j).natDegree=width j)
    (hm : ∀j,(D j).Monic) (m : Fin 30→Nat×Nat) (b : Matrix (Fin 30) (Fin 24) K)
    (r : Fin 6→K) (q : K) (δ : Fin 18 ⊕ Fin 6→K) (j : Fin 4) :
    let V0:=physical D z hdeg m b
    let M:=left18 V0
    let F:=right6 V0
    let c:=b *ᵥ viaCol (raw M F r+q•δ)
    let u:=projected M F *ᵥ δ
    (∑ i,C (c i)*X^(m i).1*(z j)^(m i).2)%ₘ (D j)=
      C q*actualU (D j) (fun k=>u (row j (Fin.cast (hdeg j) k))) := by
  dsimp only
  apply actual_U_ordered_four D z hdeg hm m
  intro j k
  rw [Matrix.mulVec_mulVec]
  let V0:=physical D z hdeg m b
  let M:=left18 V0
  let F:=right6 V0
  have hr := rowE.symm_apply_apply ⟨j,k⟩
  change rowE.symm (row j k)=⟨j,k⟩ at hr
  have h := column_transport V0 (raw M F r+q•δ) (row j k)
  rw [actual_centered_rows] at h
  change (∑ l, (stacked D z hdeg m*b) (rowE.symm (row j k)) l * viaCol (raw M F r+q•δ) l)
      = q*(projected M F *ᵥ δ) (row j k) at h
  rw [hr] at h
  exact h
#print axioms actual_tag1_centered_four_U
end D6ActualProjectedTagOne
