import D6Tag1PhysicalFourFold
set_option linter.all false
namespace D6Tag1PhysicalOrchestration
open Polynomial Matrix D6LiteralTapes D6FormalActualPorts D6LiteralAdjMV D6ActualMovingTwo D6PhysicalActualELiteral
open D6Tag1ProjectionClosure
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def SupportMat (n : Nat) (D R : K[X]) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  fun k j=>((R*X^j.val)%ₘD).coeff k.val
theorem inverse_rem_pos (n : Nat) (D R : K[X]) (hm : D.Monic) (hn : D.natDegree=n+1)
    (w : Fin (n+1)→K) (s q e : K)
    (hw : w=fun i=>s*((SupportMat n D R).adjugate *ᵥ
        (fun j : Fin (n+1)=>if j.val=0 then 1 else 0)) i)
    (hs : s*(SupportMat n D R).det=1+q*e) :
    (polyOf w*R)%ₘD=(1+C q*C e)%ₘD := by
  let S : Matrix (Fin (n+1)) (Fin (n+1)) K:=fun k j=>((R*X^j.val)%ₘD).coeff k.val
  let u : Fin (n+1)→K:=fun j=>if j.val=0 then 1 else 0
  change w=(fun i=>s*(S.adjugate *ᵥ u) i) at hw
  change s*S.det=1+q*e at hs
  have he : S *ᵥ w=(s*S.det) • u := by
    rw [hw]
    change S *ᵥ (s • (S.adjugate *ᵥ u))=(s*S.det) • u
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,
      Matrix.one_mulVec,smul_smul]
  have hdeg : D.degree=(n+1:Nat) := by rw [degree_eq_natDegree hm.ne_zero,hn]
  have hR : (1+C q*C e:K[X])%ₘD=1+C q*C e := by
    rw [←map_one C,←map_mul,←map_add]
    exact (modByMonic_eq_self_iff hm).2 (by rw [hdeg]; exact (degree_C_le).trans_lt (by exact_mod_cast Nat.zero_lt_succ n))
  rw [hR,←map_one C,←map_mul,←map_add]
  ext k
  by_cases hk:k<n+1
  · let i:Fin (n+1):=⟨k,hk⟩
    have H := congrFun he i
    change (∑ j : Fin (n+1),((R*X^j.val)%ₘD).coeff k*w j)=(s*S.det)*(if k=0 then 1 else 0) at H
    rw [coeff_rem_multiplication D R hm, H,hs,coeff_C]
    split <;> simp_all
  · have hh : ((polyOf w*R)%ₘD).degree < ↑k :=
      (degree_modByMonic_lt _ hm).trans_le (by rw [hdeg]; exact_mod_cast Nat.le_of_not_gt hk)
    rw [coeff_eq_zero_of_degree_lt hh,coeff_C,if_neg (by omega)]


noncomputable def supportInv (d raw : Fin 364→A) (j : Fin 4) {n l : Nat}
    (D : Fin (n+2)→PT) (H : Fin l→PT) : Fin (n+1)→PT :=
  let supp := actualSupportD d n (padded (List.ofFn D)) (List.ofFn H)
  let u := actualSupportInv d raw j supp.1
  fun k=>pMul (supp.2 k) u.1
noncomputable def supportE (d raw : Fin 364→A) (j : Fin 4) {n l : Nat}
    (D : Fin (n+2)→PT) (H : Fin l→PT) : PT :=
  let supp := actualSupportD d n (padded (List.ofFn D)) (List.ofFn H)
  (actualSupportInv d raw j supp.1).2
theorem supportInv_rem (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (j : Fin 4) {n l : Nat} (D : Fin (n+2)→PT) (H : Fin l→PT)
    (hm : (pol φ d D).Monic) (hn : (pol φ d D).natDegree=n+1)
    (hr : d (supportRead j)=raw (supportRead j)*
      (actualSupportD d n (padded (List.ofFn D)) (List.ofFn H)).1.num+raw (supportReadNext j)*q) :
    (pol φ d (supportInv d raw j D H)*pol φ d H)%ₘ(pol φ d D)=
      (1+C (φ q)*C (value φ d (supportE d raw j D H)))%ₘ(pol φ d D) := by
  let R := pol φ d H
  let DF := pol φ d D
  let out := actualSupportD d n (padded (List.ofFn D)) (List.ofFn H)
  let u := actualSupportInv d raw j out.1
  have hdeg : DF.degree=(n+1:Nat) := by rw [degree_eq_natDegree hm.ne_zero,hn]
  have hre := D6PhysicalMovingInputs.monic_rejoin DF (n+1) hm hn
  have hb := D6PhysicalMovingInputs.value_padded_polyOf φ d D
  have ht : pref (value φ d ∘ padded (List.ofFn H)) (n+1+((List.ofFn H).length-(n+1)))=R := by
    exact pref_tape φ d H _ (by simp; omega)
  obtain ⟨hdet,hadj⟩:=actual_support_ports φ d hd n R DF hm hdeg hre _ _ hb ht
  have ha := physical_session_inverse φ d hd (supportRead j) out.1 q
    (raw (supportRead j)) (raw (supportReadNext j)) hr
  change value φ d u.1*value φ d out.1=1+φ q*value φ d u.2 at ha
  rw [hdet] at ha
  apply inverse_rem_pos n DF R hm hn _ (value φ d u.1) _ _ _ ha
  funext k
  change value φ d (pMul (out.2 k) u.1)=_
  rw [value_mul,hadj k,mul_comm]
  rfl
#print axioms supportInv_rem
end D6Tag1PhysicalOrchestration

