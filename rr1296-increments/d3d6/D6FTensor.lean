import D6FRawAdj
import Mathlib.Tactic.LinearCombination
namespace GammaActualRawAST.Cof137
namespace Tensor
variable {A : Type*} [CommRing A]
def prodAt (t : Fin 4→A) (i : Fin 16) : A :=
  ∏j:Fin 4, if i.val.testBit j.val then t j else 1
def xorAt (i j : Fin 16) : Fin 16 := Fin.ofNat 16 (Nat.xor i.val j.val)
def andAt (i j : Fin 16) : Fin 16 := Fin.ofNat 16 (i.val &&& j.val)
theorem xorAt_val : ∀i j : Fin 16,(xorAt i j).val=Nat.xor i.val j.val := by decide
theorem andAt_val : ∀i j : Fin 16,(andAt i j).val=(i.val &&& j.val) := by decide
theorem prodAt_overlap (t : Fin 4→A) (i j : Fin 16) :
    prodAt t i*prodAt t j=prodAt t (xorAt i j)*prodAt t (andAt i j)^2 := by
  simp only [prodAt, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro k hk
  rw [xorAt_val,andAt_val]
  change _ = (if (i.val ^^^ j.val).testBit k.val then t k else 1) * _
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases h : i.val.testBit k.val <;> cases h' : j.val.testBit k.val <;> simp [h,h',pow_two]
def phaseAt (R : A) (b : Fin 4→Block A) (i : Fin 16) : Phase A :=
  (phaseTape R (List.ofFn b))[i.val]'(by rw [phaseTape,tape_length]; simp)
theorem phaseAt_tau (R : A) (b : Fin 4→Block A) (i : Fin 16) :
    (phaseAt R b i).tau=prodAt (fun j=>(b j).t) i := by
  fin_cases i <;> simp [phaseAt,phaseTape,phaseStep,prodAt,List.ofFn_succ,Fin.prod_univ_succ,Nat.testBit,Nat.shiftRight_eq_div_pow] <;> ring
theorem phaseAt_relation (R : A) (b : Fin 4→Block A) (i : Fin 16) :
    (phaseAt R b i).ds=(phaseAt R b i).tau^2+R*(phaseAt R b i).err := by
  apply tape_preserves R _ _ (List.ofFn b) _ (List.getElem_mem _)
  simp

def productsEV (T : Fin 16→A) (V : Fin 16→A) : A := ∑i,T i*V i
def overlapEV (tau ds : Fin 16→A) (U V : Fin 16→A) : A :=
  ∑i,∑j,tau (xorAt i j)*ds (andAt i j)*U i*V j
theorem actual_tensor_overlap (R : A) (b : Fin 4→Block A) (U V : Fin 16→A) :
    let T:=fun i=>(phaseAt R b i).tau
    let D:=fun i=>(phaseAt R b i).ds
    let E:=fun i=>(phaseAt R b i).err
    overlapEV T D U V = productsEV T U * productsEV T V + R * overlapEV T E U V := by
  dsimp only
  let T := fun i=>(phaseAt R b i).tau
  let D := fun i=>(phaseAt R b i).ds
  let E := fun i=>(phaseAt R b i).err
  have hprod : productsEV T U*productsEV T V = ∑ i, ∑ j, (T i*U i)*(T j*V j) := by
    simp only [productsEV,←Finset.mul_sum,←Finset.sum_mul]
  change overlapEV T D U V=productsEV T U*productsEV T V+R*overlapEV T E U V
  rw [hprod]
  unfold overlapEV
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [T,D,E,phaseAt_relation,phaseAt_tau]
  have hh := prodAt_overlap (fun k=>(b k).t) i j
  linear_combination (-U i*V j)*hh

#print axioms phaseAt_tau
#print axioms phaseAt_relation
#print axioms actual_tensor_overlap

def tensorMul (ds U V : Fin 16→A) (k : Fin 16) : A :=
  ∑ i,∑ j,if xorAt i j=k then ds (andAt i j)*U i*V j else 0
def tensorOne (i : Fin 16) : A := if i=0 then 1 else 0
def tensorKp (ds K : Fin 16→A) : Nat→Fin 16→A
  | 0 => tensorOne
  | n+1 => tensorMul ds (tensorKp ds K n) K

theorem actual_XOR_eval (tau ds U V : Fin 16→A) :
    productsEV tau (tensorMul ds U V)=overlapEV tau ds U V := by
  unfold productsEV tensorMul overlapEV
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  classical
  simp only [mul_ite,mul_zero]
  rw [Finset.sum_eq_single (xorAt i j)]
  · simp
    ring
  · intro k hk hn
    simp [Ne.symm hn]
  · simp

theorem actual_dnormStep_exact (R x bar H a b ta n erA erB : A)
    (hbar : x*bar=R) (hH : a+ta*b=x*H) :
    let δ:=ta^2+R*n
    let Hnext := (a-b*ta)*H+bar*(erA-erB*δ-b*b*n)
    x*Hnext=(a^2+R*erA)-δ*(b^2+R*erB) := by
  dsimp only
  linear_combination (b*ta-a)*hH+(erA-erB*(ta^2+R*n)-b*b*n)*hbar

theorem actual_dnorm_on_lanes (R x bar H ta n : A) (bs : Fin 4→Block A)
    (U V : Fin 16→A) (hbar : x*bar=R)
    (hH : productsEV (fun i=>(phaseAt R bs i).tau) U+
         ta*productsEV (fun i=>(phaseAt R bs i).tau) V=x*H) :
    let T := fun i=>(phaseAt R bs i).tau
    let D := fun i=>(phaseAt R bs i).ds
    let E := fun i=>(phaseAt R bs i).err
    let δ:=ta^2+R*n
    let a:=productsEV T U
    let b:=productsEV T V
    let Hnext := (a-b*ta)*H+bar*(overlapEV T E U U-overlapEV T E V V*δ-b*b*n)
    x*Hnext=productsEV T (tensorMul D U U)-δ*productsEV T (tensorMul D V V) := by
  dsimp only
  rw [actual_XOR_eval,actual_XOR_eval,actual_tensor_overlap,actual_tensor_overlap]
  have h := actual_dnormStep_exact R x bar H
      (productsEV (fun i=>(phaseAt R bs i).tau) U)
      (productsEV (fun i=>(phaseAt R bs i).tau) V)
      ta n (overlapEV (fun i=>(phaseAt R bs i).tau) (fun i=>(phaseAt R bs i).err) U U)
      (overlapEV (fun i=>(phaseAt R bs i).tau) (fun i=>(phaseAt R bs i).err) V V) hbar hH
  simpa [pow_two] using h

#print axioms actual_XOR_eval
#print axioms actual_dnormStep_exact
#print axioms actual_dnorm_on_lanes
end Tensor
end GammaActualRawAST.Cof137
