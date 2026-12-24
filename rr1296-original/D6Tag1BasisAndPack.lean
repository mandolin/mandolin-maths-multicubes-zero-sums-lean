import D6Tag1ActualBasisPort
set_option linter.all false
namespace D6Tag1ActualBasisPort
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6Tag1CenteredPhysical
open GammaActualFixedBasis GammaActualKxLane D6Tag1ActualBasis
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def sourceUS (u i : PT) : Fin 6→PT :=
   ![pConst 1,u,pMul u u,i,pMul i u,pMul (pMul i u) u]
theorem sourceUS_exact (φ : A→+*K) (d : Fin 364→A) (u i : PT) (k : Fin 6) :
    D6FormalActualPorts.value φ d (sourceUS u i k)=
      GammaActualKxLane.mon (D6FormalActualPorts.value φ d u) (D6FormalActualPorts.value φ d i) k := by
  fin_cases k <;> (simp [sourceUS,value_const,value_mul,GammaActualKxLane.mon,pow_succ] <;> ring)
def sourceBasisEval (d : Fin 364→A) (u i : PT) : Matrix (Fin 30) (Fin 24) PT :=
  fun r c=>(List.ofFn fun k : Fin 6 =>
    let x:=D6Tag1ActualBasis.B r c k
    if x=0 then pConst 0 else pMul (pConst (x:A)) (sourceUS u i k)).foldl (pAdd d) (pConst 0)
theorem sourceBasisEval_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0) (u i : PT) :
    (sourceBasisEval d u i).map (D6FormalActualPorts.value φ d)=
      fixedEval (D6FormalActualPorts.value φ d u) (D6FormalActualPorts.value φ d i) sourceBasis := by
  ext r c
  change D6FormalActualPorts.value φ d ((List.ofFn fun k : Fin 6 =>
    if D6Tag1ActualBasis.B r c k=0 then pConst 0 else
      pMul (pConst (D6Tag1ActualBasis.B r c k:A)) (sourceUS u i k)).foldl (pAdd d) (pConst 0))=_
  rw [fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
  unfold fixedEval GammaActualKxLane.value sourceBasis
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : D6Tag1ActualBasis.B r c k=0
  · simp [hk,value_const,liftSix]
  · simp [hk,value_const,value_mul,liftSix,sourceUS_exact]
def coefLive (r : Fin 30) (k : Fin 6) : Bool := decide (∃c : Fin 24,D6Tag1ActualBasis.B r c k≠0)
def startCoeff (d : Fin 364→A) (a : Fin 24→PT) (r : Fin 30) (k : Fin 6) : PT :=
   (List.ofFn fun c : Fin 24=>
      let t:=D6Tag1ActualBasis.B r c k
      if t=0 then pConst 0 else pMul (pConst (t:A)) (a c)).foldl (pAdd d) (pConst 0)
theorem startCoeff_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (a : Fin 24→PT) (r : Fin 30) (k : Fin 6) :
    D6FormalActualPorts.value φ d (startCoeff d a r k)=
       fixedCoeffs (sourceBasis (K:=K)) (fun c=>D6FormalActualPorts.value φ d (a c)) r k := by
  rw [startCoeff,fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
  unfold fixedCoeffs sourceBasis
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc:D6Tag1ActualBasis.B r c k=0 <;> simp [hc,value_const,value_mul,liftSix]
def startRead (d : Fin 364→A) (u i : PT) (a : Fin 24→PT) (r : Fin 30) : PT :=
  (List.ofFn fun k : Fin 6=>if coefLive r k then pMul (startCoeff d a r k) (sourceUS u i k) else pConst 0)
     |>.foldl (pAdd d) (pConst 0)
theorem actual_startRead_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (u i : PT) (a : Fin 24→PT) (r : Fin 30) :
    D6FormalActualPorts.value φ d (startRead d u i a r)=
       fixedStart (D6FormalActualPorts.value φ d u) (D6FormalActualPorts.value φ d i) sourceBasis
         (fun c=>D6FormalActualPorts.value φ d (a c)) r := by
  rw [startRead,fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
  unfold fixedStart GammaActualKxLane.value
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk:∃c : Fin 24,D6Tag1ActualBasis.B r c k≠0
  · simp [coefLive,hk,value_mul,startCoeff_value φ d hd,sourceUS_exact]
  · have hb : ∀c : Fin 24,D6Tag1ActualBasis.B r c k=0 := by simpa using hk
    simp [coefLive,hk,value_const,fixedCoeffs,sourceBasis,liftSix,hb]
def A_pack (d : Fin 364→A) (u i : PT) (a : Fin 24→PT) (k : Fin 12) : PT :=
    startRead d u i a ⟨k.val,by omega⟩
def B_pack (d : Fin 364→A) (u i : PT) (a : Fin 24→PT) (k : Fin 10) : PT :=
    startRead d u i a ⟨12+k.val,by omega⟩
def C_pack (d : Fin 364→A) (u i : PT) (a : Fin 24→PT) (k : Fin 8) : PT :=
    startRead d u i a ⟨22+k.val,by omega⟩
#print axioms sourceBasisEval_value
#print axioms actual_startRead_value
end D6Tag1ActualBasisPort
