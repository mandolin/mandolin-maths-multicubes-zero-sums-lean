import D6Tag1ProjectedRowsPhysical
set_option linter.all false

namespace D6Tag1PhysicalVmat
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral
open D6ActualVmat D6ActualProjectedTagOne D6Tag1RealCenteredKernel D6Tag1CenteredPhysical
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def projectedLeft (V : Matrix (Fin 18) (Fin 24) PT) : Matrix (Fin 18) (Fin 18) PT :=
  fun i j=>V i (col (.inl j))
noncomputable def projectedRight (V : Matrix (Fin 18) (Fin 24) PT) : Matrix (Fin 18) (Fin 6) PT :=
  fun i j=>V i (col (.inr j))
set_option maxHeartbeats 450000 in
theorem actual_projected_centered_U (φ : A→+*K) (d rawIn : Fin 364→A) (hd : ∀i,φ (d i)≠0) (q : A)
    (D : (j : Fin 4)→Fin (width j+1)→PT) (z : (j : Fin 4)→Fin (width j)→PT)
    (hm : ∀j,(pol φ d (D j)).Monic) (hn : ∀j,(pol φ d (D j)).natDegree=width j)
    (basis : Matrix (Fin 30) (Fin 24) PT) (keep : Fin 30→Fin 24→Bool)
    (hz : ∀i j,keep i j=false→value φ d (basis i j)=0)
    (h181 : d 181=rawIn 181+rawIn 182*q) (j : Fin 4) :
    let V := sparseProject d (physicalVmat d D z) basis keep
    let M := projectedLeft V
    let F := projectedRight V
    let a := basis.map (value φ d) *ᵥ viaCol (fun k=>value φ d (kCenter d rawIn q M F k).1)
    let u := fun k : Fin (width j)=>uLane d rawIn q M F (row j k)
    (∑ i : Fin 30,C (a i)*X^(tag1m i).1*(pol φ d (z j))^(tag1m i).2.val)%ₘ(pol φ d (D j))=
      C (φ q)*pol φ d u := by
  let V := sparseProject d (physicalVmat d D z) basis keep
  let M := projectedLeft V
  let F := projectedRight V
  let τ := fun k=>value φ d (kCenter d rawIn q M F k).1
  let aa := basis.map (value φ d) *ᵥ viaCol τ
  let pp := fun j=>(pol φ d (D j))
  let zz := fun j=>(pol φ d (z j))
  let m := fun k : Fin 30=>((tag1m k).1,(tag1m k).2.val)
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
    have hp := actual_projected_rows_value φ d hd D z hm hn basis keep hz
    change V.map (value φ d)=physical pp zz hn m (basis.map (value φ d)) at hp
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
#print axioms actual_projected_centered_U
end D6Tag1PhysicalVmat

