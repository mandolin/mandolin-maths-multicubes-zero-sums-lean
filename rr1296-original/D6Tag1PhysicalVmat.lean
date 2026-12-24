import D6Tag1CenteredPhysical
set_option linter.all false
namespace D6Tag1PhysicalVmat
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6ActualMovingTwo
open D6Tag1CenteredPhysical
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def shiftedTape {n : Nat} (a : Nat) (z : Fin n→PT) (k : Fin (a+n)) : PT :=
  if h:k.val<a then pConst 0 else z ⟨k.val-a,by omega⟩
theorem shifted_literal {n : Nat} (a : Nat) (z : Fin n→PT) :
    List.ofFn (shiftedTape a z)=List.replicate a (pConst 0)++List.ofFn z := by
  apply List.ext_getElem
  · simp
  · intro k hk hkr
    rw [List.getElem_ofFn]
    by_cases h:k<a
    · have H : k < (List.replicate a (pConst (0:A)) : List PT).length := by simpa
      rw [List.getElem_append_left H,List.getElem_replicate]
      simp [shiftedTape,h]
    · have H : (List.replicate a (pConst (0:A)) : List PT).length≤k := by simpa using Nat.le_of_not_gt h
      rw [List.getElem_append_right H,List.getElem_ofFn]
      simp [shiftedTape,h]
theorem shifted_value (φ : A→+*K) (d : Fin 364→A) {n : Nat} (a : Nat) (z : Fin n→PT) :
    pol φ d (shiftedTape a z)=X^a*pol φ d z := by
  ext k
  rw [pol,polyOf_coeff,coeff_X_pow_mul']
  by_cases hl:k<a
  · have h0:¬a≤k:=by omega
    rw [if_neg h0]
    simp [shiftedTape,hl,show k<a+n by omega,value_const]
  · rw [if_pos (Nat.le_of_not_gt hl)]
    by_cases hm:k<a+n
    · simp [shiftedTape,hl,hm,pol,polyOf_coeff,show k-a<n by omega]
    · simp [hm,pol,polyOf_coeff,show ¬k-a<n by omega]
def monoTape (d : Fin 364→A) {n : Nat} (D : Fin (n+1)→PT) (z : Fin n→PT)
    (a : Nat) (b : Fin 3) : Fin n→PT :=
  let dT := padded (List.ofFn D)
  match b.val with
  | 0 => initialRemainder d n dT (List.ofFn (shiftedTape a (fun _ : Fin 1=>pConst 1)))
  | 1 => initialRemainder d n dT (List.ofFn (shiftedTape a z))
  | _ =>
     let zz := initialRemainder d n dT (List.ofFn (mt d z z))
     initialRemainder d n dT (List.ofFn (shiftedTape a zz))
theorem monoTape_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    {n : Nat} (D : Fin (n+1)→PT) (hm : (pol φ d D).Monic) (hn : (pol φ d D).natDegree=n)
    (z : Fin n→PT) (a : Nat) (b : Fin 3) :
    pol φ d (monoTape d D z a b)=(X^a*(pol φ d z)^b.val)%ₘ(pol φ d D) := by
  let DP:=pol φ d D
  let DPt:=padded (List.ofFn D)
  have hb : ∀ k,value φ d (DPt k)=DP.coeff k := D6PhysicalMovingInputs.value_padded_polyOf φ d D
  have hrem {l : Nat} (t : Fin l→PT) :
      pol φ d (initialRemainder d n DPt (List.ofFn t))=(pol φ d t)%ₘDP :=
    dv_tape φ d hd t DPt DP hm hn hb
  fin_cases b
  · change pol φ d (initialRemainder d n DPt (List.ofFn (shiftedTape a (fun _ : Fin 1=>pConst 1))))=
        (X^a*(pol φ d z)^0)%ₘDP
    rw [hrem,shifted_value]
    simp [pol,polyOf,value_const]
  · change pol φ d (initialRemainder d n DPt (List.ofFn (shiftedTape a z)))=(X^a*(pol φ d z)^1)%ₘDP
    rw [hrem,shifted_value,pow_one]
  · change pol φ d (initialRemainder d n DPt (List.ofFn (shiftedTape a
        (initialRemainder d n DPt (List.ofFn (mt d z z))))))=(X^a*(pol φ d z)^2)%ₘDP
    rw [hrem,shifted_value,hrem,pol_mul φ d hd,pow_two]
    apply GammaActualActiveFloor.remEqual DP _ _ hm
    rw [map_mul,map_mul,GammaActualActiveFloor.remMk DP _ hm]
#print axioms shifted_literal
#print axioms monoTape_value
end D6Tag1PhysicalVmat

namespace D6Tag1PhysicalVmat
open Matrix D6FormalActualPorts D6LiteralTapes
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def sparseProject (d : Fin 364→A) {r w c : Nat}
    (V : Matrix (Fin r) (Fin w) PT) (B : Matrix (Fin w) (Fin c) PT)
    (keep : Fin w→Fin c→Bool) : Matrix (Fin r) (Fin c) PT :=
  fun i j=>((List.ofFn fun k => if keep k j then pMul (V i k) (B k j) else pConst 0)).foldl (pAdd d) (pConst 0)
theorem sparseProject_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    {r w c : Nat} (V : Matrix (Fin r) (Fin w) PT) (B : Matrix (Fin w) (Fin c) PT)
    (keep : Fin w→Fin c→Bool) (hz : ∀k j,keep k j=false→value φ d (B k j)=0) :
    (sparseProject d V B keep).map (value φ d)=V.map (value φ d)*B.map (value φ d) := by
  ext i j
  change value φ d (((List.ofFn fun k => if keep k j then pMul (V i k) (B k j) else pConst 0)).foldl (pAdd d) (pConst 0))=_
  rw [fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
  simp only [Matrix.mul_apply,Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro k _
  cases hk:keep k j
  · simp [hk,hz k j hk,value_const]
  · simp [hk,value_mul]
#print axioms sparseProject_value
end D6Tag1PhysicalVmat
