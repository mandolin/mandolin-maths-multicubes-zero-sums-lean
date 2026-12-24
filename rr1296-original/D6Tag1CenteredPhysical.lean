import D6Tag1InputBridge
import D6PhysicalTag1FourU
set_option linter.all false
namespace D6Tag1CenteredPhysical
open Matrix D6FormalActualPorts D6LiteralTapes D6LiteralAdjMV D6Tag1RealCenteredKernel
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def uDot (d : Fin 364→A) {n : Nat} (x y : Fin n→PT) : PT :=
  (List.ofFn fun k=>pMul (x k) (y k)).foldl (pAdd d) (pConst 0)
theorem uDot_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    {n : Nat} (x y : Fin n→PT) :
    value φ d (uDot d x y)=∑ k,value φ d (x k)*value φ d (y k) := by
  rw [uDot,fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
  simp [value_mul]
def reading175 (k : Fin 6) : Fin 364 := ⟨175+k.val,by omega⟩
def reading183 (k : Fin 24) : Fin 364 := ⟨183+k.val,by omega⟩
noncomputable def kernelRawPort (d raw : Fin 364→A) (M : Matrix (Fin 18) (Fin 18) PT) (F : Matrix (Fin 18) (Fin 6) PT) :
    Fin 18 ⊕ Fin 6→PT :=
  let b := fun k=>pConst (raw (reading175 k))
  let v := fun i=>uDot d (F i) b
  let dV := adjmvPort d M v
  Sum.elim (fun i=>pNeg (dV.2 i)) (fun k=>pMul dV.1 (b k))
def cleft (i : Fin 18) : Fin 24 := ⟨i.val,by omega⟩
def cright (i : Fin 6) : Fin 24 := ⟨18+i.val,by omega⟩
noncomputable def kCenter (d raw : Fin 364→A) (q : A) (M : Matrix (Fin 18) (Fin 18) PT) (F : Matrix (Fin 18) (Fin 6) PT)
    (j : Fin 18 ⊕ Fin 6) : PT × PT :=
  let k := j.elim cleft cright
  physCenter d 181 (kernelRawPort d raw M F j) q (raw 181) (raw 182) (raw (reading183 k))
noncomputable def uLane (d raw : Fin 364→A) (q : A) (M : Matrix (Fin 18) (Fin 18) PT) (F : Matrix (Fin 18) (Fin 6) PT)
    (i : Fin 18) : PT :=
  uDot d (fun j : Fin 24=>if h:j.val<18 then M i ⟨j.val,h⟩ else F i ⟨j.val-18,by omega⟩)
    (fun j : Fin 24=>if h:j.val<18 then (kCenter d raw q M F (.inl ⟨j.val,h⟩)).2
      else (kCenter d raw q M F (.inr ⟨j.val-18,by omega⟩)).2)
theorem kernelRawPort_value (φ : A→+*K) (d rawIn : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (M : Matrix (Fin 18) (Fin 18) PT) (F : Matrix (Fin 18) (Fin 6) PT)
    (j : Fin 18 ⊕ Fin 6) :
    value φ d (kernelRawPort d rawIn M F j)=
      raw (M.map (value φ d)) (F.map (value φ d)) (fun k=>φ (rawIn (reading175 k))) j := by
  let b : Fin 6→PT := fun k=>pConst (rawIn (reading175 k))
  let v : Fin 18→PT := fun i=>uDot d (F i) b
  have hv : value φ d ∘ v=F.map (value φ d) *ᵥ (fun k=>φ (rawIn (reading175 k))) := by
    funext i
    simp [v,b,uDot_value φ d hd,Matrix.mulVec,dotProduct,value_const]
  cases j with
  | inl i =>
    change value φ d (pNeg ((adjmvPort d M v).2 i))=_
    rw [value_neg,actual_adjugate_value φ d hd (by omega),hv]
    rfl
  | inr i =>
    change value φ d (pMul (adjmvPort d M v).1 (b i))=_
    rw [value_mul,actual_det_literal,actual_det_port_formal φ d M _ (maxMat_ge M) hd]
    simp [b,value_const,raw]
theorem kCenter_value (φ : A→+*K) (d rawIn : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (M : Matrix (Fin 18) (Fin 18) PT) (F : Matrix (Fin 18) (Fin 6) PT)
    (h181 : d 181=rawIn 181+rawIn 182*q) (j : Fin 18 ⊕ Fin 6) :
    value φ d (kCenter d rawIn q M F j).1=
      raw (M.map (value φ d)) (F.map (value φ d)) (fun k=>φ (rawIn (reading175 k))) j+
        φ q*value φ d (kCenter d rawIn q M F j).2 := by
  rw [←kernelRawPort_value φ d rawIn hd]
  exact physical_session_center φ d hd 181 _ q _ _ _ h181
#print axioms kernelRawPort_value
#print axioms kCenter_value
end D6Tag1CenteredPhysical

namespace D6Tag1CenteredPhysical
open Matrix D6FormalActualPorts D6LiteralTapes D6LiteralAdjMV D6Tag1RealCenteredKernel
open D6ActualProjectedTagOne
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def laneCol (j : Fin 24) : Fin 18 ⊕ Fin 6 :=
  if h:j.val<18 then .inl ⟨j.val,h⟩ else .inr ⟨j.val-18,by omega⟩
theorem laneCol_rawCol (j : Fin 18 ⊕ Fin 6) : laneCol (rawCol j)=j := by decide +revert
theorem uLane_value (φ : A→+*K) (d rawIn : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (M : Matrix (Fin 18) (Fin 18) PT) (F : Matrix (Fin 18) (Fin 6) PT)
    (i : Fin 18) :
    value φ d (uLane d rawIn q M F i)=
      (projected (M.map (value φ d)) (F.map (value φ d)) *ᵥ
        (fun j=>value φ d (kCenter d rawIn q M F j).2)) i := by
  rw [uLane,uDot_value φ d hd]
  let a := fun j : Fin 18 ⊕ Fin 6 => (projected (M.map (value φ d)) (F.map (value φ d)) i j)*
    value φ d (kCenter d rawIn q M F j).2
  have hh : ∀k:Fin 24,
      value φ d (if h:k.val<18 then M i ⟨k.val,h⟩ else F i ⟨k.val-18,by omega⟩)*
      value φ d (if h:k.val<18 then (kCenter d rawIn q M F (.inl ⟨k.val,h⟩)).2
        else (kCenter d rawIn q M F (.inr ⟨k.val-18,by omega⟩)).2)=a (laneCol k) := by
     intro k
     by_cases h:k.val<18 <;> simp [h,laneCol,a,projected]
  simp only [hh]
  have he := Equiv.sum_comp col (fun k=>a (laneCol k))
  change (∑ j : Fin 18 ⊕ Fin 6,a (laneCol (rawCol j))) = ∑ j : Fin 24,a (laneCol j) at he
  simp only [laneCol_rawCol] at he
  exact he.symm
theorem actual_uLane_centered_equation (φ : A→+*K) (d rawIn : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (M : Matrix (Fin 18) (Fin 18) PT) (F : Matrix (Fin 18) (Fin 6) PT)
    (h181 : d 181=rawIn 181+rawIn 182*q) (i : Fin 18) :
    (projected (M.map (value φ d)) (F.map (value φ d)) *ᵥ
       (fun j=>value φ d (kCenter d rawIn q M F j).1)) i=
       φ q*value φ d (uLane d rawIn q M F i) := by
  let δ := fun j=>value φ d (kCenter d rawIn q M F j).2
  have hk : (fun j=>value φ d (kCenter d rawIn q M F j).1)=
     raw (M.map (value φ d)) (F.map (value φ d)) (fun k=>φ (rawIn (reading175 k)))+φ q • δ :=
    funext (kCenter_value φ d rawIn hd q M F h181)
  rw [hk,actual_centered_rows,uLane_value φ d rawIn hd]
  rfl
#print axioms actual_uLane_centered_equation
end D6Tag1CenteredPhysical


