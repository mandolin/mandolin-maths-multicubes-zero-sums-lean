import D6Tag1PhysicalBankUpper
import D6LiteralAdjMV
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6LiteralTapes D6LiteralAdjMV GammaUpperProductionCore
variable {A I K : Type*} [CommRing A] [Nontrivial A] [Field K] [Fintype I]
def sourceDot (d : I→A) {n : Nat} (v w : Fin n→Port I A) : Port I A :=
  (List.ofFn (fun i=>pMul (v i) (w i))).foldl (pAdd d) (pConst 0)
theorem sourceDot_value (φ : A→+*K) (d : I→A) (hd : ∀ i,φ (d i)≠0)
    {n : Nat} (v w : Fin n→Port I A) :
    value φ d (sourceDot d v w)=(value φ d ∘ v) ⬝ᵥ (value φ d ∘ w) := by
  rw [sourceDot,fold_left_value φ d hd,value_const,map_zero,zero_add]
  simp [List.map_ofFn,List.sum_ofFn,value_mul,dotProduct]
noncomputable def upperAdjRow (d : I→A) {n : Nat} (M : Matrix (Fin n) (Fin n) (Port I A))
    (phi : Fin n→Port I A) : Fin n→Port I A := (adjmvPort d Mᵀ phi).2
theorem upperAdjRow_value (φ : A→+*K) (d : I→A) (hd : ∀ i,φ (d i)≠0)
    {n : Nat} (hn : 0<n) (M : Matrix (Fin n) (Fin n) (Port I A)) (phi : Fin n→Port I A) :
    value φ d ∘ upperAdjRow d M phi = (value φ d ∘ phi) ᵥ* (M.map (value φ d)).adjugate := by
  funext i
  change value φ d ((adjmvPort d Mᵀ phi).2 i)=_
  rw [actual_adjugate_value φ d hd hn]
  change (((M.map (value φ d))ᵀ).adjugate *ᵥ (value φ d ∘ phi)) i=_
  rw [←adjugate_transpose,mulVec_transpose]
theorem actual_read_observation (φ : A→+*K) (d : I→A) (hd : ∀ i,φ (d i)≠0)
    (f : K[X]) (hf : f.Monic) (hn : 0<f.natDegree) (α x : AdjoinRoot f)
    (M : Matrix (Fin f.natDegree) (Fin f.natDegree) (Port I A))
    (phi repr : Fin f.natDegree→Port I A)
    (hM : M.map (value φ d)=alphaMatrix f hf α)
    (hr : ∀ i,value φ d (repr i)=(powerBasisAux' hf).repr x i) :
    value φ d (sourceDot d (upperAdjRow d M phi) repr)=obs f hf α (value φ d ∘ phi) x := by
  rw [sourceDot_value φ d hd,upperAdjRow_value φ d hd hn,hM]
  have hh : (value φ d ∘ repr)=(powerBasisAux' hf).repr x := funext hr
  rw [hh]
  rfl
theorem actual_H_from_v0 (φ : A→+*K) (d : I→A) (hd : ∀ i,φ (d i)≠0)
    (f : K[X]) (hf : f.Monic) (hn : 0<f.natDegree) (α : AdjoinRoot f)
    (M : Matrix (Fin f.natDegree) (Fin f.natDegree) (Port I A)) (phi : Fin f.natDegree→Port I A)
    (i0 : Fin f.natDegree) (hM : M.map (value φ d)=alphaMatrix f hf α)
    (hr : ∀ i,(powerBasisAux' hf).repr 1 i=if i=i0 then 1 else 0) :
    value φ d (upperAdjRow d M phi i0)=obs f hf α (value φ d ∘ phi) 1 := by
  have hh := congrFun (upperAdjRow_value φ d hd hn M phi) i0
  change value φ d (upperAdjRow d M phi i0)=_ at hh
  rw [hh,hM]
  unfold obs dotProduct
  rw [Finset.sum_eq_single i0]
  · simp [hr]
  · intro i _ hi; simp [hr,hi]
  · simp
#print axioms actual_read_observation
#print axioms actual_H_from_v0
end D6Tag1ActualUpperPorts

