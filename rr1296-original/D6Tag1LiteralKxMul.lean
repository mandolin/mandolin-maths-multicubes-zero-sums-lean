import D6Tag1LiteralKxError
set_option linter.all false
namespace D6Tag1FixedDV
open GammaActualKxLane D6FormalActualPorts D6Tag1ActualUpperPorts
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
def kcub (d : I→A) (a b : Fin 3→Port I A) : Fin 3→Port I A :=
  ![pAdd d (pMul (a 0) (b 0)) (pMul (pConst 2) (pAdd d (pMul (a 1) (b 2)) (pMul (a 2) (b 1)))),
    pAdd d (pAdd d (pMul (a 0) (b 1)) (pMul (a 1) (b 0))) (pMul (pMul (pConst 2) (a 2)) (b 2)),
    pAdd d (pAdd d (pMul (a 0) (b 2)) (pMul (a 1) (b 1))) (pMul (a 2) (b 0))]
def kxLowMul (d : I→A) (x y : Fin 6→Port I A) (j : Fin 6) : Port I A :=
  let a := fun i : Fin 3 => x ⟨i.val,by omega⟩
  let b := fun i : Fin 3 => x ⟨i.val+3,by omega⟩
  let c := fun i : Fin 3 => y ⟨i.val,by omega⟩
  let e := fun i : Fin 3 => y ⟨i.val+3,by omega⟩
  if h : j.val<3 then pSub d (kcub d a c ⟨j.val,h⟩) (kcub d b e ⟨j.val,h⟩)
  else pAdd d (kcub d a e ⟨j.val-3,by omega⟩) (kcub d b c ⟨j.val-3,by omega⟩)
set_option maxHeartbeats 550000 in
theorem kxLowMul_read (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (x y : Fin 6→Port I A) (k : Fin 6) :
    value φ d (kxLowMul d x y k)=rawMul (value φ d ∘ x) (value φ d ∘ y) k := by
  fin_cases k <;>
    (norm_num [kxLowMul,kcub,rawMul,rawIndex,rawFactor,Fin.sum_univ_succ,Fin.succ,Function.comp_def,
       value_pSub φ d hd,value_add φ d _ _ hd,value_mul,value_const,map_ofNat] <;> ring)
def kxMul (d : I→A) (u i q eu ei : Port I A) (x y : PhysicalKx I A) : PhysicalKx I A :=
  ⟨kxLowMul d x.c y.c,kxErrorProduct d u i q eu ei x y⟩
theorem kxMul_read (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (u i q eu ei : Port I A) (x y : PhysicalKx I A) :
    (kxMul d u i q eu ei x y).read φ d=
    times (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei)
        (x.read φ d) (y.read φ d) := by
  have h := kxErrorProduct_read φ d hd u i q eu ei x y
  have hc : value φ d ∘ kxLowMul d x.c y.c = rawMul (value φ d ∘ x.c) (value φ d ∘ y.c) :=
    funext (kxLowMul_read φ d hd x.c y.c)
  unfold PhysicalKx.read kxMul times at *
  simp only [hc,h]
#print axioms kxLowMul_read
#print axioms kxMul_read
end D6Tag1FixedDV


