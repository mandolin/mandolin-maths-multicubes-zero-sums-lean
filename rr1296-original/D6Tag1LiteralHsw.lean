import D6Tag1DirectReadTapes
import D6Tag1ActualSlotM
import D6Tag1ActualFSource
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT GammaUpperProductionCore
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
theorem true_repr_one (f : K[X]) (hf : f.Monic) (hn : f.natDegree=33)
    (i : Fin f.natDegree) :
    (powerBasisAux' hf).repr (1:AdjoinRoot f) i=if i=(⟨0,by omega⟩ : Fin f.natDegree) then 1 else 0 := by
  have h : (1:K[X]).degree<f.degree := by rw [degree_one,degree_eq_natDegree hf.ne_zero,hn]; decide
  have he := (Polynomial.modByMonic_eq_self_iff hf).2 h
  have hr : (powerBasisAux' hf).repr (mk f (1:K[X])) i=(1:K[X]).coeff i.val := by
    rw [powerBasisAux'_repr_apply_to_fun,modByMonicHom_mk,he]
  rw [map_one] at hr
  rw [hr,coeff_one]
  simp [Fin.ext_iff]
noncomputable def literalHsw (d raw : Fin 364→A) {n : Nat} (hn : n=33)
    (M : Matrix (Fin n) (Fin n) PT) (g : Fin 12→PT) : PT×PT×PT :=
  let u := fun i=>phiBank raw (Fin.cast hn i)
  let v := upperAdjRow d M u
  (v ⟨0,by omega⟩,sourceDot d v (shortReadTape sourceXBank n),sourceDot d v (shortReadTape g n))
theorem literalHsw_reads (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (f : K[X]) (hf : f.Monic) (hn : f.natDegree=33) (α : AdjoinRoot f)
    (M : Matrix (Fin f.natDegree) (Fin f.natDegree) PT) (g : Fin 12→PT)
    (hM : M.map (value φ d)=alphaMatrix f hf α) :
    let v := literalHsw d raw hn M g
    let u := fun i=>value φ d (phiBank raw (Fin.cast hn i))
    value φ d v.1=obs f hf α u 1 ∧
    value φ d v.2.1=obs f hf α u (mk f (1+C 18*X)) ∧
    value φ d v.2.2=obs f hf α u (mk f (bankPoly φ d g)) := by
  let p := fun i=>phiBank raw (Fin.cast hn i)
  refine ⟨actual_H_from_v0 φ d hd f hf (by omega) α M p ⟨0,by omega⟩ hM (true_repr_one f hf hn), ?_, ?_⟩
  · have h := directShortRead φ d hd f hf hn α M p hM sourceXBank (by decide : 1<33)
    rw [sourceXPoly] at h
    change value φ d (sourceDot d (upperAdjRow d M p) (shortReadTape sourceXBank f.natDegree)) =
      obs f hf α (value φ d ∘ p) (mk f (1+C 18*X))
    exact h
  · exact directShortRead φ d hd f hf hn α M p hM g (by decide : 11<33)
#print axioms literalHsw_reads
end D6Tag1ActualUpperPorts



