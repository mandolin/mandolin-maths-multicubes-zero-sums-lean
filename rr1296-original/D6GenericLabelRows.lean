import D6GammaLink8
import D6Tag1ProjectedCenterU
set_option linter.all false
namespace AtlasD6GenericLabelRows
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral
open D6ActualVmat D6ActualProjectedTagOne D6Tag1RealCenteredKernel D6Tag1CenteredPhysical D6Tag1PhysicalVmat
variable {A K:Type*}[CommRing A][Nontrivial A][Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def labelPhysical {n:Nat}(D z:Fin 4→K[X])(hdeg:∀j,(D j).natDegree=width j)
 (m:Fin n→Nat×Nat)(b:Matrix (Fin n) (Fin 24) K):Matrix (Fin 18) (Fin 24) K:=
 fun i j=>(stacked D z hdeg m*b) (rowE.symm i) j
noncomputable def labelVmat {n:Nat}(m:Fin n→Nat×Fin 3) (d : Fin 364→A)
    (D : (j : Fin 4)→Fin (width j+1)→PT) (z : (j : Fin 4)→Fin (width j)→PT) :
    Matrix (Fin 18) (Fin n) PT :=
  fun i k=>let r:=rowE.symm i; monoTape d (D r.1) (z r.1) (m k).1 (m k).2 r.2
theorem label_projected_rows_value {n:Nat}(m:Fin n→Nat×Fin 3) (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (D : (j : Fin 4)→Fin (width j+1)→PT) (z : (j : Fin 4)→Fin (width j)→PT)
    (hm : ∀j,(pol φ d (D j)).Monic)
    (hn : ∀j,(pol φ d (D j)).natDegree=width j)
    (basis : Matrix (Fin n) (Fin 24) PT) (keep : Fin n→Fin 24→Bool)
    (hz : ∀i j,keep i j=false→value φ d (basis i j)=0) :
    (sparseProject d (labelVmat m d D z) basis keep).map (value φ d)=
    labelPhysical (fun j=>pol φ d (D j)) (fun j=>pol φ d (z j)) hn
      (fun j=>((m j).1,(m j).2.val)) (basis.map (value φ d)) := by
  rw [sparseProject_value φ d hd _ _ _ hz]
  ext i j
  simp only [labelPhysical,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  let R := rowE.symm i
  have he := monoTape_value φ d hd (D R.1) (hm R.1) (hn R.1) (z R.1) (m k).1 (m k).2
  have he' := congrArg (fun p:K[X]=>p.coeff R.2.val) he
  simp only [pol,polyOf_coeff,dif_pos R.2.isLt,Function.comp_apply] at he'
  change value φ d (monoTape d (D R.1) (z R.1) (m k).1 (m k).2 R.2)*value φ d (basis k j)=_
  rw [he']
  rfl
set_option maxHeartbeats 450000 in
theorem label_projected_centered_U {n:Nat}(mon:Fin n→Nat×Fin 3) (φ : A→+*K) (d rawIn : Fin 364→A) (hd : ∀i,φ (d i)≠0) (q : A)
    (D : (j : Fin 4)→Fin (width j+1)→PT) (z : (j : Fin 4)→Fin (width j)→PT)
    (hm : ∀j,(pol φ d (D j)).Monic) (hn : ∀j,(pol φ d (D j)).natDegree=width j)
    (basis : Matrix (Fin n) (Fin 24) PT) (keep : Fin n→Fin 24→Bool)
    (hz : ∀i j,keep i j=false→value φ d (basis i j)=0)
    (h181 : d 181=rawIn 181+rawIn 182*q) (j : Fin 4) :
    let V := sparseProject d (labelVmat mon d D z) basis keep
    let M := projectedLeft V
    let F := projectedRight V
    let a := basis.map (value φ d) *ᵥ viaCol (fun k=>value φ d (kCenter d rawIn q M F k).1)
    let u := fun k : Fin (width j)=>uLane d rawIn q M F (row j k)
    (∑ i : Fin n,C (a i)*X^(mon i).1*(pol φ d (z j))^(mon i).2.val)%ₘ(pol φ d (D j))=
      C (φ q)*pol φ d u := by
  let V := sparseProject d (labelVmat mon d D z) basis keep
  let M := projectedLeft V
  let F := projectedRight V
  let τ := fun k=>value φ d (kCenter d rawIn q M F k).1
  let aa := basis.map (value φ d) *ᵥ viaCol τ
  let pp := fun j=>(pol φ d (D j))
  let zz := fun j=>(pol φ d (z j))
  let m := fun k : Fin n=>((mon k).1,(mon k).2.val)
  let u := fun i=>value φ d (uLane d rawIn q M F i)
  have H := actual_U_ordered_four pp zz hn hm m aa (φ q) u ?_ j
  · have he : actualU (pp j) (fun k=>u (row j (Fin.cast (hn j) k)))=
        pol φ d (fun k : Fin (width j)=>uLane d rawIn q M F (row j k)) := by
      ext k
      by_cases hk:k<(pp j).natDegree
      · let i:Fin (pp j).natDegree:=⟨k,hk⟩
        have hh:k<width j:=by simpa only [←hn j] using hk
        change (actualU (pp j) (fun k=>u (row j (Fin.cast (hn j) k)))).coeff i.val=_
        rw [actual_U_low]
        unfold pol
        rw [polyOf_coeff,dif_pos hh]
        rfl
      · have hh:¬k<width j:=by simpa only [←hn j] using hk
        rw [actual_U_high _ _ _ (Nat.le_of_not_gt hk)]
        unfold pol
        rw [polyOf_coeff,dif_neg hh]
    rw [he] at H
    exact H
  · intro j k
    have hp := label_projected_rows_value mon φ d hd D z hm hn basis keep hz
    change V.map (value φ d)=labelPhysical pp zz hn m (basis.map (value φ d)) at hp
    have hM : M.map (value φ d)=left18 (V.map (value φ d)) := rfl
    have hF : F.map (value φ d)=right6 (V.map (value φ d)) := rfl
    have hu := actual_uLane_centered_equation φ d rawIn hd q M F h181 (row j k)
    change (projected (M.map (value φ d)) (F.map (value φ d)) *ᵥ τ) (row j k)=_ at hu
    rw [hM,hF,←column_transport,hp] at hu
    have hR := rowE.symm_apply_apply ⟨j,k⟩
    change rowE.symm (row j k)=⟨j,k⟩ at hR
    change ((stacked pp zz hn m * basis.map (value φ d))*ᵥ viaCol τ) (rowE.symm (row j k))=_ at hu
    rw [hR,←Matrix.mulVec_mulVec] at hu
    exact hu

#print axioms label_projected_centered_U
end AtlasD6GenericLabelRows