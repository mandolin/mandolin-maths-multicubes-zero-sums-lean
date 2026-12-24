import D6ActualTag1D0E
set_option linter.all false
namespace D6Tag1ProjectionClosure
open Polynomial Matrix D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
theorem rem_sum (D : K[X]) {ι : Type*} (S : Finset ι) (f : ι→K[X]) :
    (∑ i ∈ S,f i)%ₘD=∑ i ∈ S,(f i)%ₘD := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi,add_modByMonic,ih]
theorem coeff_rem_multiplication {n : Nat} (D R : K[X]) (hm : D.Monic)
    (w : Fin n→K) (k : Nat) :
    ((polyOf w*R)%ₘD).coeff k=
      ∑ j : Fin n, ((R*X^j.val)%ₘD).coeff k*w j := by
  rw [polyOf,Finset.sum_mul,rem_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  have h : C (w j)*X^j.val*R=C (w j)*(R*X^j.val) := by ac_rfl
  rw [h,GammaActualActiveFloor.remC D _ hm,coeff_C_mul,mul_comm]
noncomputable def S9 (D R : K[X]) : Matrix (Fin 9) (Fin 9) K :=
  fun k j=>((R*X^j.val)%ₘD).coeff k.val
theorem inverse_rem9 (D R : K[X]) (hm : D.Monic) (hn : D.natDegree=9)
    (w : Fin 9→K) (s q e : K)
    (hw : w=fun i=>s*((S9 D R).adjugate *ᵥ
        (fun j : Fin 9=>if j.val=0 then 1 else 0)) i)
    (hs : s*(S9 D R).det=1+q*e) :
    (polyOf w*R)%ₘD=(1+C q*C e)%ₘD := by
  let S : Matrix (Fin 9) (Fin 9) K:=fun k j=>((R*X^j.val)%ₘD).coeff k.val
  let u : Fin 9→K:=fun j=>if j.val=0 then 1 else 0
  change w=(fun i=>s*(S.adjugate *ᵥ u) i) at hw
  change s*S.det=1+q*e at hs
  have he : S *ᵥ w=(s*S.det) • u := by
    rw [hw]
    change S *ᵥ (s • (S.adjugate *ᵥ u))=(s*S.det) • u
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,
      Matrix.one_mulVec,smul_smul]
  have hdeg : D.degree=(9:Nat) := by rw [degree_eq_natDegree hm.ne_zero,hn]
  have hR : (1+C q*C e:K[X])%ₘD=1+C q*C e := by
    rw [←map_one C,←map_mul,←map_add]
    exact (modByMonic_eq_self_iff hm).2 (by rw [hdeg]; exact (degree_C_le).trans_lt (by decide))
  rw [hR,←map_one C,←map_mul,←map_add]
  ext k
  by_cases hk:k<9
  · let i:Fin 9:=⟨k,hk⟩
    have H := congrFun he i
    change (∑ j : Fin 9,((R*X^j.val)%ₘD).coeff k*w j)=(s*S.det)*(if k=0 then 1 else 0) at H
    rw [coeff_rem_multiplication D R hm, H,hs,coeff_C]
    split <;> simp_all
  · have hh : ((polyOf w*R)%ₘD).degree < ↑k :=
      (degree_modByMonic_lt _ hm).trans_le (by rw [hdeg]; exact_mod_cast Nat.le_of_not_gt hk)
    rw [coeff_eq_zero_of_degree_lt hh,coeff_C,if_neg (by omega)]
#print axioms inverse_rem9
end D6Tag1ProjectionClosure

namespace D6Tag1ProjectionClosure
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral
open GammaActualLowerPortalJoined
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def a215 (d raw : Fin 364→A) (G : Fin 10→PT) :=
  pMul (pConst 6) (lowerLeadInv d raw (lead215 G)).1
theorem a215_exact (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (G : Fin 10→PT) (h215 : d 215=raw 215*(lead215 G).num+raw 216*q) :
    value φ d (a215 d raw G)*value φ d (G 9)=1+φ q*value φ d (tau215 d raw G) := by
  have H := h215Tape_exact φ d raw hd q G h215
  simpa [a215,h215Tape,value_mul,value_const,map_ofNat,mul_assoc] using H
theorem D0_binding (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (G : Fin 10→PT)
    (h215 : d 215=raw 215*(lead215 G).num+raw 216*q)
    (h217 : d 217=raw 217+raw 218*q) :
    pol φ d (D0Tape d raw q G)=
     monicDen (value φ d (a215 d raw G)) (φ q) (pol φ d G) (pol φ d (zeta217Tape d raw q G)) := by
  have HA := a215_exact φ d raw hd q G h215
  unfold monicDen
  ext k
  rw [coeff_add,coeff_C_mul,coeff_C_mul]
  rcases lt_trichotomy k 9 with h|rfl|h
  · have hh:k<10:=by omega
    simp only [pol,polyOf_coeff,dif_pos hh,D0Tape,monic9Tape,zeta217Tape,dif_pos h,Function.comp_apply]
    have H := physical_session_center φ d hd 217
      (pMul (G ⟨k,hh⟩) (a215 d raw G)) q (raw 217) (raw 218) (raw ⟨219+k,by omega⟩) h217
    unfold pair217 lowerD0Center
    simp only [a215,value_mul] at H ⊢
    linear_combination H
  · simp [pol,polyOf_coeff,D0Tape,monic9Tape,zeta217Tape,value_const,value_neg,HA]
  · have hh:¬k<10:=by omega
    simp [pol,polyOf_coeff,hh]
theorem actual_N_to_E0 (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (G : Fin 10→PT) (h215 : d 215=raw 215*(lead215 G).num+raw 216*q)
    (h217 : d 217=raw 217+raw 218*q) {l m : Nat} (H : Fin l→PT) (err : Fin m→PT)
    (N : K[X]) (hN : N=pol φ d H*pol φ d G+C (φ q)*pol φ d err) :
    let D0 := D0Tape d raw q G
    let D := pol φ d D0
    let E0 := E0Tape d (padded (List.ofFn D0)) H G (zeta217Tape d raw q G) err (tau215 d raw G) (G 9)
    N%ₘD=C (φ q)*pol φ d E0 := by
  dsimp only
  obtain ⟨hm,hn,hb⟩:=D0Tape_spec φ d raw q G
  rw [actual_E0_tape φ d hd _ _ hm hn hb]
  have he := D0_binding φ d raw hd q G h215 h217
  rw [he]
  exact actual_prescale_from_active _ _ _ _ _ _ _ _ _ hN (a215_exact φ d raw hd q G h215) (he ▸ hm)
#print axioms D0_binding
#print axioms actual_N_to_E0
end D6Tag1ProjectionClosure


namespace D6Tag1ProjectionClosure
open Polynomial Matrix D6LiteralTapes D6FormalActualPorts D6LiteralAdjMV D6PhysicalProjectionZ D6PhysicalActualELiteral
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
theorem actual_228_rem (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (G : Fin 10→PT) (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT)
    (h228 : d 228=raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d raw q G)))
      (List.ofFn (projectionR d a b c))).1.num+raw 229*q) :
    let D0 := D0Tape d raw q G
    let bD := padded (List.ofFn D0)
    let rt := List.ofFn (projectionR d a b c)
    let inv := projectInvTape d raw bD rt
    let e := (physInv d 228 (actualSupportD d 8 bD rt).1 (raw 228) (raw 229)).2
    let D := pol φ d D0
    (pol φ d inv*((pol φ d b)^2-pol φ d a*pol φ d c))%ₘD=
     (1+C (φ q)*C (value φ d e))%ₘD := by
  dsimp only
  let D0 := D0Tape d raw q G
  let bD := padded (List.ofFn D0)
  let rt := projectionR d a b c
  let inv := projectInvTape d raw bD (List.ofFn rt)
  let u := physInv d 228 (actualSupportD d 8 bD (List.ofFn rt)).1 (raw 228) (raw 229)
  let D := pol φ d D0
  let R := (pol φ d b)^2-pol φ d a*pol φ d c
  obtain ⟨hm,hn,hb⟩:=D0Tape_spec φ d raw q G
  have hR : polyOf (value φ d ∘ rt)=R := tag1_projectionR_tape φ d hd a b c
  have H := actual_228_inverse_tape φ d raw hd q bD D R hm hn hb rt hR h228
  change (polyOf (value φ d ∘ inv)*R)%ₘD=(1+C (φ q)*C (value φ d u.2))%ₘD
  exact inverse_rem9 D R hm hn (value φ d ∘ inv) (value φ d u.1) _ _ (funext H.2) H.1
#print axioms actual_228_rem
end D6Tag1ProjectionClosure

