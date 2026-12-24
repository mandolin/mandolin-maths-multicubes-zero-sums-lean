import D6GenericLabelFold
set_option linter.all false
namespace AtlasD6GenericLabelABC
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6Tag1CenteredPhysical
open D6Tag1PhysicalVmat D6ActualProjectedTagOne D6ActualVmat D6PhysicalActualELiteral
open GammaActualFixedBasis D6Tag1ActualBasis
open AtlasD6GenericLabelPacks AtlasD6GenericLabelRows AtlasD6GenericLabelBasis
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def label_A_pack (n:Nat)(B:Fin (msize n)→Fin 24→Fin 6→ℤ)(d : Fin 364→A) (u i : PT) (a : Fin 24→PT) (k : Fin (n+1)) : PT :=
 startRead B d u i a (ixA n k)
def label_B_pack (n:Nat)(B:Fin (msize n)→Fin 24→Fin 6→ℤ)(d : Fin 364→A) (u i : PT) (a : Fin 24→PT) (k : Fin (n-1)) : PT :=
 startRead B d u i a (ixB n k)
def label_C_pack (n:Nat)(B:Fin (msize n)→Fin 24→Fin 6→ℤ)(d : Fin 364→A) (u i : PT) (a : Fin 24→PT) (k : Fin (n-3)) : PT :=
 startRead B d u i a (ixC n k)
set_option maxHeartbeats 520000 in
theorem label_actual_ABC_with_U (n:Nat)(B:Fin (msize n)→Fin 24→Fin 6→ℤ)(φ : A→+*K) (d rawIn : Fin 364→A) (hd : ∀i,φ (d i)≠0) (q : A)
    (D : (j : Fin 4)→Fin (width j+1)→PT) (z : (j : Fin 4)→Fin (width j)→PT)
    (hm : ∀j,(pol φ d (D j)).Monic) (hn : ∀j,(pol φ d (D j)).natDegree=width j)
    (u i : PT) (h181 : d 181=rawIn 181+rawIn 182*q) (j : Fin 4) :
    let basis := basisEval B d u i
    let V := sparseProject d (labelVmat (mono n) d D z) basis (basisKeep B)
    let M := projectedLeft V
    let F := projectedRight V
    let aa := viaCol (fun k=>(kCenter d rawIn q M F k).1)
    let U := fun k : Fin (width j)=>uLane d rawIn q M F (row j k)
    (pol φ d (label_A_pack n B d u i aa)+pol φ d (label_B_pack n B d u i aa)*pol φ d (z j)+
      pol φ d (label_C_pack n B d u i aa)*(pol φ d (z j))^2)%ₘ(pol φ d (D j))=
      C (φ q)*pol φ d U := by
  let basis := basisEval B d u i
  let V := sparseProject d (labelVmat (mono n) d D z) basis (basisKeep B)
  let M := projectedLeft V
  let F := projectedRight V
  let a := viaCol (fun k=>(kCenter d rawIn q M F k).1)
  let U := fun k : Fin (width j)=>uLane d rawIn q M F (row j k)
  have H := label_projected_centered_U (mono n) φ d rawIn hd q D z hm hn basis (basisKeep B)
       (basisKeep_zero B φ d hd u i) h181 j
  have hc : (fun r=>value φ d (startRead B d u i a r))=
      basis.map (value φ d)*ᵥ viaCol (fun k=>value φ d (kCenter d rawIn q M F k).1) := by
    funext r
    rw [startRead_value B φ d hd,actual_Fixed_eval_eq_start,← basisEval_value B φ d hd]
    rfl
  change ((∑ r : Fin (msize n),C ((basis.map (value φ d)*ᵥviaCol (fun k=>value φ d (kCenter d rawIn q M F k).1)) r)*
     X^(mono n r).1*(pol φ d (z j))^(mono n r).2.val)%ₘ(pol φ d (D j)))=C (φ q)*pol φ d U at H
  rw [←hc,label_scalar_packs] at H
  exact H
#print axioms label_actual_ABC_with_U
end AtlasD6GenericLabelABC