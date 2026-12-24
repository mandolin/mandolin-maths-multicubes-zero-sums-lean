import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace D6FormalActualPorts
variable {I A K : Type*} [Fintype I] [CommRing A] [Field K]
def m (d : I→A) (s : I→ℕ) : A := ∏ i,d i ^ s i
structure Port (I A : Type*) where
  num : A
  den : I→ℕ
def flat (d : I→A) (p : Port I A) (b : I→ℕ) := p.num*m d (fun i=>b i-p.den i)
def value (φ : A→+*K) (d : I→A) (p : Port I A) : K := φ p.num / φ (m d p.den)
theorem mon_add (d : I→A) (a b : I→ℕ) :
    m d (fun i=>a i+b i)=m d a*m d b := by simp [m,pow_add,Finset.prod_mul_distrib]
theorem mon_mul (d : I→A) (a : I→ℕ) (n : ℕ) : m d (fun i=>a i*n)=m d a^n := by
  simp [m,pow_mul,Finset.prod_pow]
theorem mon_sub (d : I→A) (a b : I→ℕ) (h : ∀i,b i≤a i) :
    m d (fun i=>a i-b i)*m d b=m d a := by
  rw [←mon_add]; congr 1; funext i; exact Nat.sub_add_cancel (h i)
theorem den_unit (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0) (a : I→ℕ) :
    φ (m d a)≠0 := by
  simpa [m] using Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ Finset.univ) => pow_ne_zero (a i) (hd i))
theorem physical_flat_value (φ : A→+*K) (d : I→A) (p : Port I A) (b : I→ℕ)
    (h : ∀i,p.den i≤b i) (hd : ∀i,φ (d i)≠0) :
    φ (flat d p b)=value φ d p*φ (m d b) := by
  have h0 := den_unit φ d hd p.den
  have h1 := congrArg φ (mon_sub d b p.den h)
  rw [map_mul] at h1
  unfold flat value
  rw [map_mul]
  field_simp
  rw [mul_assoc,h1]
open Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
def matrixPort (d : I→A) (M : Matrix V V (Port I A)) (b : I→ℕ) : Port I A :=
   ⟨(M.map (fun t=>flat d t b)).det,fun i=>b i*Fintype.card V⟩
theorem actual_det_port_formal (φ : A→+*K) (d : I→A) (M : Matrix V V (Port I A)) (b : I→ℕ)
    (h : ∀i j k,(M i j).den k≤b k) (hd : ∀i,φ (d i)≠0) :
    value φ d (matrixPort d M b)=(M.map (value φ d)).det := by
  have hB := den_unit φ d hd b
  have hm : (M.map (fun t=>φ (flat d t b))) = φ (m d b) • M.map (value φ d) := by
    ext i j
    change φ (flat d (M i j) b)=φ (m d b) * value φ d (M i j)
    rw [mul_comm]; exact physical_flat_value φ d _ _ (h i j) hd
  have hc := (RingHom.map_det φ (M.map (fun t=>flat d t b)))
  change φ ((M.map (fun t=>flat d t b)).det) = (M.map (fun t=>φ (flat d t b))).det at hc
  rw [hm,det_smul] at hc
  unfold value matrixPort
  simp only [mon_mul,map_pow]
  rw [hc]
  field_simp
  rfl
theorem actual_leaf_clear_formal (φ : A→+*K) (hinj : Function.Injective φ)
    (d : I→A) (hd : ∀i,φ (d i)≠0) (N H S Z E : Port I A)
    (h : 4*value φ d Z^3-value φ d S^6+value φ d H^6=value φ d N*value φ d E) :
    let t := fun i=>H.den i+S.den i+Z.den i+E.den i+N.den i
    4*flat d Z (fun i=>t i*2)^3-flat d S t^6+flat d H t^6=
      N.num*flat d E (fun i=>t i*6-N.den i) := by
  let t := fun i=>H.den i+S.den i+Z.den i+E.den i+N.den i
  have b1 : ∀i,H.den i≤t i := by intro i; dsimp [t]; omega
  have b2 : ∀i,S.den i≤t i := by intro i; dsimp [t]; omega
  have b3 : ∀i,Z.den i≤t i*2 := by intro i; dsimp [t]; omega
  have b4 : ∀i,E.den i≤t i*6-N.den i := by intro i; dsimp [t]; omega
  have b5 : ∀i,N.den i≤t i*6 := by intro i; dsimp [t]; omega
  have hd' := den_unit φ d hd N.den
  have hden := congrArg φ (mon_sub d (fun i=>t i*6) N.den b5)
  rw [map_mul,mon_mul,map_pow] at hden
  apply hinj
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  change 4*φ (flat d Z (fun i=>t i*2))^3-φ (flat d S t)^6+φ (flat d H t)^6=
    φ N.num*φ (flat d E (fun i=>t i*6-N.den i))
  rw [physical_flat_value φ d Z _ b3 hd,physical_flat_value φ d S _ b2 hd,
      physical_flat_value φ d H _ b1 hd,physical_flat_value φ d E _ b4 hd,mon_mul,map_pow]
  calc
    _ = φ (m d t)^6*(4*value φ d Z^3-value φ d S^6+value φ d H^6) := by ring
    _ = _ := by rw [h,←hden]; unfold value; field_simp
#print axioms actual_det_port_formal
#print axioms actual_leaf_clear_formal

def pNeg (p : Port I A) : Port I A := ⟨-p.num,p.den⟩
def pMul (p q : Port I A) : Port I A := ⟨p.num*q.num,fun i=>p.den i+q.den i⟩
def pPow (p : Port I A) (n : ℕ) : Port I A := ⟨p.num^n,fun i=>p.den i*n⟩
def pConst (x : A) : Port I A := ⟨x,fun _=>0⟩
def pAdd (d : I→A) (p q : Port I A) : Port I A :=
  let b := fun i=>max (p.den i) (q.den i)
  ⟨flat d p b+flat d q b,b⟩
theorem value_neg (φ : A→+*K) (d : I→A) (p : Port I A) :
    value φ d (pNeg p) = -value φ d p := by simp [value,pNeg,neg_div]
theorem value_mul (φ : A→+*K) (d : I→A) (p q : Port I A) :
    value φ d (pMul p q)=value φ d p*value φ d q := by simp [value,pMul,mon_add,div_mul_div_comm]
theorem value_pow (φ : A→+*K) (d : I→A) (p : Port I A) (n : ℕ) :
    value φ d (pPow p n)=value φ d p^n := by simp [value,pPow,mon_mul,div_pow]
theorem value_const (φ : A→+*K) (d : I→A) (x : A) :
    value φ d (pConst x)=φ x := by simp [value,pConst,m]
theorem value_add (φ : A→+*K) (d : I→A) (p q : Port I A) (hd : ∀i,φ (d i)≠0) :
    value φ d (pAdd d p q)=value φ d p+value φ d q := by
  let b := fun i=>max (p.den i) (q.den i)
  change φ (flat d p b+flat d q b)/φ (m d b)=_
  rw [map_add,physical_flat_value φ d p b (fun _=>le_max_left ..) hd,
    physical_flat_value φ d q b (fun _=>le_max_right ..) hd,←add_mul,mul_div_cancel_right₀ _ (den_unit φ d hd b)]

def physicalZ (H W : Port I A) : Port I A := pMul (pMul (pConst 3) H) W
def physicalE (d : I→A) (H K3 K6 q : Port I A) : Port I A :=
    pMul (pAdd d (pMul (pMul (pConst 108) (pPow H 3)) K3) (pNeg K6)) (pPow q 9)
theorem physical_Z_E_values (φ : A→+*K) (d : I→A) (H W K3 K6 q : Port I A)
    (hd : ∀i,φ (d i)≠0) :
    value φ d (physicalZ H W) = 3*value φ d H*value φ d W ∧
    value φ d (physicalE d H K3 K6 q) =
       (108*value φ d H^3*value φ d K3-value φ d K6)*value φ d q^9 := by
  simp [physicalZ,physicalE,value_mul,value_pow,value_const,value_add φ d _ _ hd,value_neg,sub_eq_add_neg,map_ofNat]

#print axioms physical_Z_E_values


theorem physical_Γ_single_result (φ : A→+*K) (hinj : Function.Injective φ)
    (d : I→A) (hd : ∀i,φ (d i)≠0)
    (M : Matrix V V (Port I A)) (b : I→ℕ) (hM : ∀i j k,(M i j).den k≤b k)
    (H S W K3 K6 q : Port I A)
    (hupper : 4*(3*value φ d H*value φ d W)^3-value φ d S^6+value φ d H^6=
      (M.map (value φ d)).det *
      ((108*value φ d H^3*value φ d K3-value φ d K6)*value φ d q^9)) :
    let N := matrixPort d M b
    let Z := physicalZ H W
    let E := physicalE d H K3 K6 q
    let t := fun i=>H.den i+S.den i+Z.den i+E.den i+N.den i
    4*flat d Z (fun i=>t i*2)^3-flat d S t^6+flat d H t^6=
      N.num*flat d E (fun i=>t i*6-N.den i) := by
  apply actual_leaf_clear_formal φ hinj d hd
  rw [(physical_Z_E_values φ d H W K3 K6 q hd).1,
    (physical_Z_E_values φ d H W K3 K6 q hd).2,actual_det_port_formal φ d M b hM hd]
  exact hupper
#print axioms physical_Γ_single_result


theorem physical_clear_any_specialization {B : Type*} [CommRing B] (ψ : A→+*B)
    (d : I→A) (N H S Z E : Port I A)
    (h : let t := fun i=>H.den i+S.den i+Z.den i+E.den i+N.den i
      4*flat d Z (fun i=>t i*2)^3-flat d S t^6+flat d H t^6=N.num*flat d E (fun i=>t i*6-N.den i)) :
    let t := fun i=>H.den i+S.den i+Z.den i+E.den i+N.den i
    4*(ψ (flat d Z (fun i=>t i*2)))^3-ψ (flat d S t)^6+ψ (flat d H t)^6=
      ψ N.num*ψ (flat d E (fun i=>t i*6-N.den i)) := by
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg ψ h
#print axioms physical_clear_any_specialization

def pSum (d : I→A) : List (Port I A)→Port I A
  | [] => pConst 0
  | b::bs => pAdd d b (pSum d bs)
theorem value_sum (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (l : List (Port I A)) : value φ d (pSum d l)=(l.map (value φ d)).sum := by
  induction l with
  | nil => simp [pSum,value_const]
  | cons a l ih => simp [pSum,value_add φ d _ _ hd,ih]
def pDot (d : I→A) {n : ℕ} (x y : Fin n→Port I A) : Port I A :=
  pSum d (List.ofFn (fun i=>pMul (x i) (y i)))
theorem value_dot (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    {n : ℕ} (x y : Fin n→Port I A) :
    value φ d (pDot d x y)=∑ i,value φ d (x i)*value φ d (y i) := by
  rw [pDot,value_sum φ d hd]
  simp [List.map_ofFn,List.sum_ofFn,value_mul]
def pColProd (d : I→A) {n : ℕ} (M : Matrix (Fin n) (Fin n) (Port I A)) (x : Fin n→Port I A) :
    Fin n→Port I A := fun i=>pDot d (M i) x
theorem value_prod_columns (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) (Port I A)) (x : Fin n→Port I A) (i : Fin n) :
    value φ d (pColProd d M x i)=((M.map (value φ d)).mulVec (fun j=>value φ d (x j))) i :=
  value_dot φ d hd (M i) x
#print axioms value_dot
#print axioms value_prod_columns


variable [DecidableEq I]
def unitPort (j : I) : Port I A := ⟨1,fun i=>if i=j then 1 else 0⟩
theorem unit_den (d : I→A) (j : I) : m d (unitPort j : Port I A).den=d j := by
  classical
  rw [m,Finset.prod_eq_single j]
  · simp [unitPort]
  · intro b _ hb; simp [unitPort,hb]
  · simp
theorem unit_val (φ : A→+*K) (d : I→A) (j : I) :
    value φ d (unitPort j)=1/φ (d j) := by simp [value,unitPort,unit_den,m,Finset.prod_ite_eq']

def physInv (d : I→A) (j : I) (x : Port I A) (η ξ : A) : Port I A × Port I A :=
  (pMul (unitPort j) (pConst (η*m d x.den)),pMul (unitPort j) (pConst (-ξ)))

theorem physical_inv_same_literal (d : I→A) (j : I) (x : Port I A) (η ξ : A) :
    (physInv d j x η ξ).1.num=η*m d x.den ∧ (physInv d j x η ξ).2.num= -ξ ∧
    (physInv d j x η ξ).1.den=(unitPort j : Port I A).den ∧
    (physInv d j x η ξ).2.den=(unitPort j : Port I A).den := by
  simp [physInv,pMul,pConst,unitPort]

theorem physical_session_inverse (φ : A→+*K) (d : I→A) (hd : ∀k,φ (d k)≠0)
    (j : I) (x : Port I A) (q η ξ : A) (hj : d j=η*x.num+ξ*q) :
    value φ d (physInv d j x η ξ).1*value φ d x=
      1+φ q*value φ d (physInv d j x η ξ).2 := by
  have hn : φ (m d x.den)≠0 := den_unit φ d hd x.den
  have hroot : φ (d j)=φ η*φ x.num+φ ξ*φ q := by rw [hj,map_add,map_mul,map_mul]
  simp only [physInv,value_mul,unit_val,value_const,map_mul,map_neg]
  unfold value
  have hw := hd j
  field_simp [hn,hw]
  rw [hroot]
  ring

def physCenter (d : I→A) (j : I) (x : Port I A) (q η ξ v : A) : Port I A × Port I A :=
   (pMul (unitPort j) (pAdd d (pMul (pConst η) x) (pConst (q*v))),
    pMul (unitPort j) (pAdd d (pConst v) (pNeg (pMul (pConst ξ) x))))

theorem physical_center_same_literal (d : I→A) (j : I) (x : Port I A) (q η ξ v : A) :
    (physCenter d j x q η ξ v).1.den=(fun i=>(unitPort j : Port I A).den i+x.den i) ∧
    (physCenter d j x q η ξ v).2.den=(fun i=>(unitPort j : Port I A).den i+x.den i) := by
  simp [physCenter,pMul,pConst,pAdd,pNeg]

theorem physical_session_center (φ : A→+*K) (d : I→A) (hd : ∀k,φ (d k)≠0)
    (j : I) (x : Port I A) (q η ξ v : A) (hj : d j=η+ξ*q) :
    value φ d (physCenter d j x q η ξ v).1=
      value φ d x+φ q*value φ d (physCenter d j x q η ξ v).2 := by
  have hw := hd j
  have hroot : φ (d j)=φ η+φ ξ*φ q := by rw [hj,map_add,map_mul]
  simp only [physCenter,value_mul,unit_val,value_const,map_mul,value_add φ d _ _ hd,value_neg]
  field_simp
  rw [hroot]
  ring
#print axioms physical_inv_same_literal
#print axioms physical_session_inverse
#print axioms physical_center_same_literal
#print axioms physical_session_center

end D6FormalActualPorts

namespace D6FormalActualPorts
variable {A K : Type*} [CommRing A] [Field K]
def supportRead (j : Fin 4) : Fin 364 := ⟨207+2*j.val,by omega⟩
def supportReadNext (j : Fin 4) : Fin 364 := ⟨208+2*j.val,by omega⟩
def actualSupportInv (d raw : Fin 364→A) (j : Fin 4) (x : Port (Fin 364) A) :
    Port (Fin 364) A × Port (Fin 364) A :=
  physInv d (supportRead j) x (raw (supportRead j)) (raw (supportReadNext j))
theorem actualSupportRead_absolute :
    List.ofFn (fun j : Fin 4=>(supportRead j).val)= [207,209,211,213] := by decide
theorem same_tag1_session_four (φ : A→+*K) (d raw : Fin 364→A)
    (hd : ∀k,φ (d k)≠0) (x : Fin 4→Port (Fin 364) A) (q : A) (det : Fin 4→K)
    (hm : ∀j, value φ d (x j)=det j)
    (hr : ∀j,d (supportRead j)=raw (supportRead j)*(x j).num+raw (supportReadNext j)*q)
    (j : Fin 4) :
    value φ d (actualSupportInv d raw j (x j)).1*det j =
      1+φ q*value φ d (actualSupportInv d raw j (x j)).2 := by
  rw [←hm j]
  exact physical_session_inverse φ d hd _ _ q _ _ (hr j)
#print axioms actualSupportRead_absolute
#print axioms same_tag1_session_four
end D6FormalActualPorts


namespace D6FormalActualPorts
open Matrix
variable {A K : Type*} [CommRing A] [Field K]
theorem same_tag1_support_matrix (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀k,φ (d k)≠0)
    (q : A) (n : Fin 4→Nat)
    (M : (j : Fin 4)→Matrix (Fin (n j)) (Fin (n j)) (Port (Fin 364) A))
    (b : Fin 4→Fin 364→Nat) (hb : ∀ j r c k,((M j) r c).den k≤b j k)
    (T : (j : Fin 4)→Matrix (Fin (n j)) (Fin (n j)) K)
    (hM : ∀ j r c,value φ d (M j r c)=T j r c)
    (hr : ∀j,d (supportRead j)=raw (supportRead j)*(matrixPort d (M j) (b j)).num+raw (supportReadNext j)*q)
    (j : Fin 4) :
    let x := matrixPort d (M j) (b j)
    let inv := actualSupportInv d raw j x
    value φ d inv.1*(T j).det = 1+φ q*value φ d inv.2 := by
  dsimp only
  apply same_tag1_session_four φ d raw hd (fun i=>matrixPort d (M i) (b i)) q (fun i=>(T i).det) _ hr j
  intro i
  rw [actual_det_port_formal φ d (M i) (b i) (hb i) hd]
  congr 1
  ext r c
  exact hM i r c
#print axioms same_tag1_support_matrix
end D6FormalActualPorts
