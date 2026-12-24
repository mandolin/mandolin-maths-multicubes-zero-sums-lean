import D6PhysicalProjectionCenters
set_option linter.all false
namespace D6PhysicalProjectionZ
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6LiteralAdjMV D6PhysicalProjectionCenters D6ActualMovingTwo
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def BTape (d : Fin 364→A) (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT) (k : Fin 21) : PT :=
  let c2 := fun i : Fin 15=>mulTape d c c i.val
  pAdd d (mulTape d poleP c2 k.val) (pNeg (mulTape d a b k.val))
noncomputable def projectInvTape (d raw : Fin 364→A) (D : Nat→PT) (R : List PT) (k : Fin 9) : PT :=
  let cp := actualSupportD d 8 D R
  let u := physInv d 228 cp.1 (raw 228) (raw 229)
  pMul u.1 (cp.2 k)
noncomputable def Z0Tape (d raw : Fin 364→A) (D : Nat→PT) (R : List PT)
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT) : Fin 9→PT :=
  let s := projectInvTape d raw D R
  let t := List.ofFn fun k : Fin 29 => mulTape d (BTape d a b c) s k.val
  initialRemainder d 9 D t
theorem B_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀ i,φ (d i)≠0)
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT) :
    polyOf (value φ d ∘ BTape d a b c)=
    GammaActualLowerTerminal.P*(polyOf (value φ d ∘ c))^2-
      polyOf (value φ d ∘ a)*polyOf (value φ d ∘ b) := by
  have hP : polyOf (value φ d ∘ (poleP : Fin 7→PT))=GammaActualLowerTerminal.P := by
    simp [polyOf,poleP,Fin.sum_univ_succ,value_const,map_ofNat,map_neg,C_neg,C_ofNat,
      GammaActualLowerTerminal.P] <;> ring
  have hC := full_mul_tape φ d hd c c
  let c2 := fun i : Fin 15=>mulTape d c c i.val
  change polyOf (value φ d ∘ c2)=_ at hC
  rw [←hP,pow_two,←hC]
  ext k
  rw [polyOf_coeff,coeff_sub,←mulTape_coeff φ d hd a b k]
  rw [←mulTape_coeff φ d hd poleP c2 k]
  by_cases hk:k<21
  · rw [dif_pos hk]
    simp only [Function.comp_apply,BTape,value_add φ d _ _ hd,value_neg,sub_eq_add_neg,c2]
  · rw [dif_neg hk]
    have hz {n m : Nat} (a1 : Fin n→PT) (a2 : Fin m→PT) (h : n+m-1≤k) :
        value φ d (mulTape d a1 a2 k)=0 := by
      rw [mulTape_value φ d hd]
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      have hne : i.val+j.val≠k := by omega
      rw [if_neg hne]
    rw [hz _ _ (by omega),hz _ _ (by omega),sub_zero]
theorem projection_Z0_remainder (φ : A→+*K) (d raw : Fin 364→A)
    (hd : ∀ i,φ (d i)≠0)
    (bD : Nat→PT) (D : K[X]) (hdm : D.Monic) (hdeg : D.natDegree=9)
    (hD : ∀ k,value φ d (bD k)=D.coeff k)
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT) :
    let R := List.ofFn (projectionR d a b c)
    let s := polyOf (value φ d ∘ projectInvTape d raw bD R)
    tap φ d (Z0Tape d raw bD R a b c)=
      ((GammaActualLowerTerminal.P*(polyOf (value φ d ∘ c))^2-
        polyOf (value φ d ∘ a)*polyOf (value φ d ∘ b))*s)%ₘD := by
  dsimp only [tap,Z0Tape]
  rw [dv_tape φ d hd _ bD D hdm hdeg hD]
  have H:=full_mul_tape φ d hd (BTape d a b c)
    (projectInvTape d raw bD (List.ofFn (projectionR d a b c)))
  change (polyOf (fun i : Fin 29=>value φ d (mulTape d (BTape d a b c) (projectInvTape d raw bD (List.ofFn (projectionR d a b c))) i.val)))%ₘD=_
  rw [H,B_value φ d hd]
#print axioms projection_Z0_remainder
end D6PhysicalProjectionZ

namespace D6PhysicalProjectionZ
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6LiteralAdjMV D6PhysicalProjectionCenters
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
theorem actual_228_inverse_tape (φ : A→+*K) (d raw : Fin 364→A)
    (hd : ∀ i,φ (d i)≠0) (q : A)
    (bD : Nat→PT) (D R : K[X]) (hdm : D.Monic) (hdeg : D.natDegree=9)
    (hD : ∀ k,value φ d (bD k)=D.coeff k)
    (rt : Fin 19→PT)
    (hR : polyOf (value φ d ∘ rt)=R)
    (h228 : d 228=raw 228*(actualSupportD d 8 bD (List.ofFn rt)).1.num+raw 229*q) :
    let S : Matrix (Fin 9) (Fin 9) K := fun k j=>((R*X^j.val)%ₘD).coeff k.val
    let out := actualSupportD d 8 bD (List.ofFn rt)
    let u := physInv d 228 out.1 (raw 228) (raw 229)
    value φ d u.1*S.det=1+φ q*value φ d u.2 ∧
    ∀k,value φ d (projectInvTape d raw bD (List.ofFn rt) k)=
      value φ d u.1*(S.adjugate *ᵥ (fun i=>if i.val=0 then 1 else 0)) k := by
  have hdeg' : D.degree=9 := by rw [degree_eq_natDegree hdm.ne_zero,hdeg]; norm_num
  have hre := D6PhysicalMovingInputs.monic_rejoin D 9 hdm hdeg
  have ht : pref (value φ d ∘ padded (List.ofFn rt)) (8+1+((List.ofFn rt).length-(8+1)))=R :=
    (D6ActualMovingTwo.pref_tape φ d rt _ (by simp)).trans hR
  obtain ⟨hdet,hadj⟩:=actual_support_ports φ d hd 8 R D hdm hdeg' hre _ _ hD ht
  constructor
  · rw [←hdet]
    exact physical_session_inverse φ d hd 228 _ q _ _ h228
  · intro k
    simp only [projectInvTape,value_mul]
    rw [hadj k]
#print axioms actual_228_inverse_tape
end D6PhysicalProjectionZ



namespace D6PhysicalProjectionZ
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6LiteralAdjMV D6PhysicalProjectionCenters
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def ZTape (d raw : Fin 364→A) (q : A) (D : Nat→PT) (R : List PT)
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT) (k : Fin 9) : PT × PT :=
  centerZ d raw q k (Z0Tape d raw D R a b c k)
theorem actual_Z_230_from_228 (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (bD : Nat→PT) (D : K[X]) (hdm : D.Monic) (hdeg : D.natDegree=9)
    (hD : ∀ k,value φ d (bD k)=D.coeff k)
    (h230 : d 230=raw 230+raw 231*q)
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT) :
    let R := List.ofFn (projectionR d a b c)
    let z := ZTape d raw q bD R a b c
    let inv := tap φ d (projectInvTape d raw bD R)
    tap φ d (fun k=>(z k).1)=
      ((GammaActualLowerTerminal.P*(polyOf (value φ d ∘ c))^2-
        polyOf (value φ d ∘ a)*polyOf (value φ d ∘ b))*inv)%ₘD+
         C (φ q)*tap φ d (fun k=>(z k).2) := by
  dsimp only
  have hv := tap_center φ d q (fun k=>(ZTape d raw q bD (List.ofFn (projectionR d a b c)) a b c k).1)
    (Z0Tape d raw bD (List.ofFn (projectionR d a b c)) a b c)
    (fun k=>(ZTape d raw q bD (List.ofFn (projectionR d a b c)) a b c k).2)
    (fun k=>physical_session_center φ d hd 230 _ q _ _ _ h230)
  rw [hv,projection_Z0_remainder φ d raw hd bD D hdm hdeg hD a b c] <;> rfl
#print axioms actual_Z_230_from_228
end D6PhysicalProjectionZ

