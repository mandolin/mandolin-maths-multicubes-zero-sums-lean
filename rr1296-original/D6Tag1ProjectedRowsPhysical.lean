import D6Tag1PhysicalVmat
set_option linter.all false

namespace D6Tag1PhysicalVmat
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral
open D6ActualVmat D6ActualProjectedTagOne
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def tag1m (k : Fin 30) : Nat × Fin 3 :=
  if k.val<12 then (k.val,0) else if k.val<22 then (k.val-12,1) else (k.val-22,2)
noncomputable def physicalVmat (d : Fin 364→A)
    (D : (j : Fin 4)→Fin (width j+1)→PT) (z : (j : Fin 4)→Fin (width j)→PT) :
    Matrix (Fin 18) (Fin 30) PT :=
  fun i k=>let r:=rowE.symm i; monoTape d (D r.1) (z r.1) (tag1m k).1 (tag1m k).2 r.2
theorem actual_projected_rows_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (D : (j : Fin 4)→Fin (width j+1)→PT) (z : (j : Fin 4)→Fin (width j)→PT)
    (hm : ∀j,(pol φ d (D j)).Monic)
    (hn : ∀j,(pol φ d (D j)).natDegree=width j)
    (basis : Matrix (Fin 30) (Fin 24) PT) (keep : Fin 30→Fin 24→Bool)
    (hz : ∀i j,keep i j=false→value φ d (basis i j)=0) :
    (sparseProject d (physicalVmat d D z) basis keep).map (value φ d)=
    physical (fun j=>pol φ d (D j)) (fun j=>pol φ d (z j)) hn
      (fun j=>((tag1m j).1,(tag1m j).2.val)) (basis.map (value φ d)) := by
  rw [sparseProject_value φ d hd _ _ _ hz]
  ext i j
  simp only [physical,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  let R := rowE.symm i
  have he := monoTape_value φ d hd (D R.1) (hm R.1) (hn R.1) (z R.1) (tag1m k).1 (tag1m k).2
  have he' := congrArg (fun p:K[X]=>p.coeff R.2.val) he
  simp only [pol,polyOf_coeff,dif_pos R.2.isLt,Function.comp_apply] at he'
  change value φ d (monoTape d (D R.1) (z R.1) (tag1m k).1 (tag1m k).2 R.2)*value φ d (basis k j)=_
  rw [he']
  rfl
#print axioms actual_projected_rows_value
end D6Tag1PhysicalVmat

