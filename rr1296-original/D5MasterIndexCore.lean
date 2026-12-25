import Lean
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
namespace D5MasterIndexCore
def rrMonomials (n:Nat):List (Nat×Nat) :=
 (List.range 3).flatMap fun b=>(List.range (n+1-2*b)).map fun a=>(a,b)
def masterMon (i:Fin 66):Nat×Nat := (rrMonomials 23)[i.val]?.getD (0,0)
def masterOffset (b:Nat):Nat := if b=0 then 0 else if b=1 then 24 else 46
def indexOf (p:Nat×Nat):Nat := masterOffset p.2+p.1
theorem master_count : (rrMonomials 23).length=66 := by decide
theorem inverse_value : ∀i:Fin 66,indexOf (masterMon i)=i.val := by decide
theorem master_injective (i j:Fin 66)(h:masterMon i=masterMon j):i=j := by
  apply Fin.ext
  rw [←inverse_value i,←inverse_value j,h]
theorem selected_index (i:Fin 66)(p:Nat×Nat)(h:masterMon i=p):
 i.val=indexOf p := by rw [←h,inverse_value]
def adjusted (n:Nat)(isInfinity:Bool)(j:Nat):Nat×Nat :=
 let m:=(rrMonomials n)[j]?.getD (0,0)
 (if isInfinity then m.1+23-n else m.1,m.2)
def checkN (n:Nat):Bool :=
 (List.range (rrMonomials n).length).all fun j =>
  [false,true].all fun flag =>
    let p:=adjusted n flag j
    indexOf p<66 && (rrMonomials 23)[indexOf p]?.getD (0,0)==p
theorem all_supported_indices : (List.range' 9 15).all checkN=true := by decide
theorem source_selected_correct (n j:Nat)(flag:Bool)(hn:9≤n)(hn':n≤23)
    (hj:j<(rrMonomials n).length):
  indexOf (adjusted n flag j)<66 ∧ (rrMonomials 23)[indexOf (adjusted n flag j)]?.getD (0,0)=adjusted n flag j := by
  have Hn:n∈List.range' 9 15 := by
    rw [List.mem_range'_1]; omega
  have H := (List.all_eq_true.mp all_supported_indices) n Hn
  unfold checkN at H
  have HJ := (List.all_eq_true.mp H) j (List.mem_range.mpr hj)
  have HF : flag∈[false,true] := by cases flag <;> decide
  have E := (List.all_eq_true.mp HJ) flag HF
  simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using E
#print axioms master_count
#print axioms inverse_value
#print axioms master_injective
#print axioms selected_index
#print axioms all_supported_indices
#print axioms source_selected_correct
end D5MasterIndexCore
