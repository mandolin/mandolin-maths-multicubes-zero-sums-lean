import D6GammaRingBerk
import D6PhysicalAdjHorner
import D6PhysicalAdjScale
import D6PhysicalTag1SessionFour
set_option linter.all false
namespace D6LiteralAdjMV
open Polynomial Matrix D6GammaRingBerk D6GammaBerkMath D6FormalActualPorts
variable {A I : Type*} [CommRing A] [Nontrivial A] [Fintype I]
noncomputable def listHorner {n : Nat} (B : Matrix (Fin n) (Fin n) A) (y : Fin n→A)
    (k : Nat) : Nat→Fin n→A
  | 0 => y
  | l+1 => B*ᵥlistHorner B y (k+1) l +
      get (berk (matList B)) (n-(k+1)) • y
theorem listHorner_actual {n : Nat} (B : Matrix (Fin n) (Fin n) A) (y : Fin n→A)
    (k l : Nat) (h : k+l≤n) :
    listHorner B y k l=D6PhysicalAdjHorner.physical B y k l := by
  induction l generalizing k with
  | zero => rfl
  | succ l ih =>
    have h1 : k+1+l≤n := by omega
    have h2 : n-(k+1)≤n := by omega
    have hh : n-(n-(k+1))=k+1 := by omega
    rw [listHorner,D6PhysicalAdjHorner.physical,ih _ h1,actual_berk_get,revCoeff,if_pos h2,hh]
theorem actual_list_det {n : Nat} (B : Matrix (Fin n) (Fin n) A) :
    (-1:A)^n * get (berk (matList B)) n = B.det := by
  rw [actual_berk_get,revCoeff,if_pos (Nat.le_refl _),Nat.sub_self,coeff_zero_eq_eval_zero,
      Matrix.eval_charpoly]
  have h0 : Matrix.scalar (Fin n) (0:A) = 0 := by ext i j; simp [Matrix.scalar]
  rw [h0,zero_sub,Matrix.det_neg,Fintype.card_fin]
  rw [←mul_assoc,←pow_add,←Nat.two_mul,pow_mul]
  simp
theorem actual_list_adj {n : Nat} (B : Matrix (Fin n) (Fin n) A) (y : Fin n→A) (hn : 0<n) :
    (-1:A)^(n-1) • listHorner B y 0 (n-1)=B.adjugate *ᵥ y := by
  rw [listHorner_actual _ _ _ _ (by omega)]
  simpa only [Fintype.card_fin] using D6PhysicalAdjHorner.physical_raw_adjugate B y (by simpa)
noncomputable def maxMat {n : Nat} (M : Matrix (Fin n) (Fin n) (Port I A)) (i : I) :=
    (Finset.univ : Finset (Fin n × Fin n)).sup (fun rc=>(M rc.1 rc.2).den i)
noncomputable def maxVec {n : Nat} (u : Fin n→Port I A) (i : I) :=
    (Finset.univ : Finset (Fin n)).sup (fun r=>(u r).den i)
theorem maxMat_ge {n : Nat} (M : Matrix (Fin n) (Fin n) (Port I A)) (r c : Fin n) (i : I) :
    (M r c).den i≤maxMat M i :=
  Finset.le_sup (f:=fun rc : Fin n×Fin n=>(M rc.1 rc.2).den i) (Finset.mem_univ (r,c))
theorem maxVec_ge {n : Nat} (u : Fin n→Port I A) (r : Fin n) (i : I) :
    (u r).den i≤maxVec u i :=
  Finset.le_sup (f:=fun j=>(u j).den i) (Finset.mem_univ r)
noncomputable def adjmvPort (d : I→A) {n : Nat} (M : Matrix (Fin n) (Fin n) (Port I A)) (u : Fin n→Port I A) :
    Port I A × (Fin n→Port I A) :=
  let b := maxMat M
  let h := maxVec u
  let B := M.map (fun p=>flat d p b)
  let y := fun r=>flat d (u r) h
  (⟨(-1)^n*get (berk (matList B)) n,fun k=>b k*n⟩,
   fun i=>⟨((-1:A)^(n-1) • listHorner B y 0 (n-1)) i,fun k=>b k*(n-1)+h k⟩)
theorem actual_det_literal {n : Nat} (d : I→A) (M : Matrix (Fin n) (Fin n) (Port I A))
    (u : Fin n→Port I A) :
    (adjmvPort d M u).1=matrixPort d M (maxMat M) := by
  unfold adjmvPort matrixPort
  simp [actual_list_det]
#print axioms actual_list_det
#print axioms actual_list_adj
#print axioms actual_det_literal
end D6LiteralAdjMV


namespace D6LiteralAdjMV
open Matrix D6FormalActualPorts
variable {A I K : Type*} [CommRing A] [Nontrivial A] [Field K] [Fintype I]
theorem actual_adjugate_value (φ : A→+*K) (d : I→A) (hd : ∀k,φ (d k)≠0)
    {n : Nat} (hn : 0<n) (M : Matrix (Fin n) (Fin n) (Port I A)) (u : Fin n→Port I A)
    (i : Fin n) :
    value φ d ((adjmvPort d M u).2 i)=((M.map (value φ d)).adjugate *ᵥ (value φ d ∘u)) i := by
  let b := maxMat M
  let h := maxVec u
  let B := M.map (fun p=>flat d p b)
  let y := fun r=>flat d (u r) h
  have hM : φ.mapMatrix B=φ (m d b)•M.map (value φ d) := by
    ext r c
    change φ (flat d (M r c) b)=φ (m d b)*value φ d (M r c)
    rw [mul_comm]
    exact physical_flat_value φ d _ _ (maxMat_ge M r c) hd
  have hu : φ ∘ y=φ (m d h)•(value φ d ∘ u) := by
    funext r
    change φ (flat d (u r) h)=φ (m d h)*value φ d (u r)
    rw [mul_comm]
    exact physical_flat_value φ d _ _ (maxVec_ge u r) hd
  have hb := den_unit φ d hd b
  have hh := den_unit φ d hd h
  unfold adjmvPort value
  dsimp only
  change φ (((-1)^(n-1)•listHorner B y 0 (n-1)) i)/φ (m d (fun k=>b k*(n-1)+h k))=_
  rw [actual_list_adj B y hn,RingHom.map_mulVec]
  change (φ.mapMatrix B.adjugate *ᵥ (φ ∘ y)) i / _ = _
  rw [RingHom.map_adjugate,hM,hu,D6PhysicalAdjScale.adjmv_scale_entries]
  simp only [mon_add,mon_mul,map_mul,map_pow,Fintype.card_fin]
  rw [mul_comm (φ (m d b)^(n-1)*φ (m d h)),mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ hb) hh)]
  rfl
#print axioms actual_adjugate_value
end D6LiteralAdjMV
