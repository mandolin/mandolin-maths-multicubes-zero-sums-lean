
import D6Tag1BasisAndPack
set_option linter.all false
namespace D6Tag1ActualBasisPort
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6Tag1CenteredPhysical
open D6Tag1PhysicalVmat D6ActualProjectedTagOne D6ActualVmat D6PhysicalActualELiteral
open GammaActualFixedBasis D6Tag1ActualBasis
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
theorem sourceBasisEval_mask (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (u i : PT) (r : Fin 30) (c : Fin 24) (hk : frozenKeep r c=false) :
    value φ d (sourceBasisEval d u i r c)=0 := by
  have H := congrFun (congrFun (sourceBasisEval_value φ d hd u i) r) c
  have H' := congrFun (congrFun (matrix_frozen_true φ d hd u i) r) c
  exact H.trans (H'.symm.trans (frozenKeep_basis_zero φ d hd u i r c hk))
theorem scalar_packs (k : Fin 30→K) (z : K[X]) :
    (∑ i : Fin 30,C (k i)*X^(tag1m i).1*z^(tag1m i).2.val)=
        polyOf (fun i : Fin 12=>k ⟨i.val,by omega⟩)+
        polyOf (fun i : Fin 10=>k ⟨12+i.val,by omega⟩)*z+
        polyOf (fun i : Fin 8=>k ⟨22+i.val,by omega⟩)*z^2 := by
  simp [polyOf,tag1m,Fin.sum_univ_succ] <;> ring
set_option maxHeartbeats 520000 in
theorem frozen_actual_ABC_with_U (φ : A→+*K) (d rawIn : Fin 364→A) (hd : ∀i,φ (d i)≠0) (q : A)
    (D : (j : Fin 4)→Fin (width j+1)→PT) (z : (j : Fin 4)→Fin (width j)→PT)
    (hm : ∀j,(pol φ d (D j)).Monic) (hn : ∀j,(pol φ d (D j)).natDegree=width j)
    (u i : PT) (h181 : d 181=rawIn 181+rawIn 182*q) (j : Fin 4) :
    let basis := sourceBasisEval d u i
    let V := sparseProject d (physicalVmat d D z) basis frozenKeep
    let M := projectedLeft V
    let F := projectedRight V
    let aa := viaCol (fun k=>(kCenter d rawIn q M F k).1)
    let U := fun k : Fin (width j)=>uLane d rawIn q M F (row j k)
    (pol φ d (A_pack d u i aa)+pol φ d (B_pack d u i aa)*pol φ d (z j)+
      pol φ d (C_pack d u i aa)*(pol φ d (z j))^2)%ₘ(pol φ d (D j))=
      C (φ q)*pol φ d U := by
  let basis := sourceBasisEval d u i
  let V := sparseProject d (physicalVmat d D z) basis frozenKeep
  let M := projectedLeft V
  let F := projectedRight V
  let a := viaCol (fun k=>(kCenter d rawIn q M F k).1)
  let U := fun k : Fin (width j)=>uLane d rawIn q M F (row j k)
  have H := actual_projected_centered_U φ d rawIn hd q D z hm hn basis frozenKeep
       (sourceBasisEval_mask φ d hd u i) h181 j
  have hc : (fun r=>value φ d (startRead d u i a r))=
      basis.map (value φ d)*ᵥ viaCol (fun k=>value φ d (kCenter d rawIn q M F k).1) := by
    funext r
    rw [actual_startRead_value φ d hd,actual_Fixed_eval_eq_start,← sourceBasisEval_value φ d hd]
    rfl
  change ((∑ r : Fin 30,C ((basis.map (value φ d)*ᵥviaCol (fun k=>value φ d (kCenter d rawIn q M F k).1)) r)*
     X^(tag1m r).1*(pol φ d (z j))^(tag1m r).2.val)%ₘ(pol φ d (D j)))=C (φ q)*pol φ d U at H
  rw [←hc,scalar_packs] at H
  exact H
#print axioms frozen_actual_ABC_with_U
end D6Tag1ActualBasisPort
