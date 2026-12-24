import D6Tag1LiteralKxLanes
set_option linter.all false
namespace D6Tag1FixedDV
open Polynomial GammaActualKxLane GammaActualKxUnified GammaActualFixedOneReplay
open D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
def kxErrorCell (d : I→A) (u i eu ei : Port I A) (U J : Nat) : Port I A :=
  let t := if U≥3 then pMul eu (sourcePow i J) else pConst 0
  let a := if J≥2 then pAdd d t (pMul ei (pConst (if U≥3 then 2 else 1))) else t
  if U≥3 ∨ J≥2 then pMul a (sourcePow u (U%3)) else a
theorem kxErrorCell_read (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (u i eu ei : Port I A) (U J : Nat) :
    value φ d (kxErrorCell d u i eu ei U J)=carry (value φ d u) (value φ d i) (value φ d eu) (value φ d ei) U J := by
  by_cases hu : U≥3 <;> by_cases hj : J≥2 <;>
    simp [kxErrorCell,carry,hu,hj,value_const,value_add φ d _ _ hd,value_mul,sourcePow_value,map_ofNat] <;> ring
def kxErrorList (d : I→A) (u i eu ei : Port I A) (x y : PhysicalKx I A) : List (Port I A) :=
  (List.ofFn fun a : Fin 6 => List.ofFn fun b : Fin 6 =>
    if 3≤a.val%3+b.val%3 ∨ 2≤a.val/3+b.val/3
    then pMul (pMul (x.c a) (y.c b)) (kxErrorCell d u i eu ei (a.val%3+b.val%3) (a.val/3+b.val/3))
    else pConst 0).flatten
def kxErrorProduct (d : I→A) (u i q eu ei : Port I A) (x y : PhysicalKx I A) : Port I A :=
  let h:=pAdd d (pMul x.e (kxVal d u i q y)) (pMul (kxLow d u i x) y.e)
  (kxErrorList d u i eu ei x y).foldl (pAdd d) h
theorem kxErrorProduct_read (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (u i q eu ei : Port I A) (x y : PhysicalKx I A) :
    value φ d (kxErrorProduct d u i q eu ei x y)=
      (times (value φ d u) (value φ d i) (value φ d q) (value φ d eu) (value φ d ei)
        (x.read φ d) (y.read φ d)).e := by
  rw [kxErrorProduct,fold_left_value φ d hd,value_add φ d _ _ hd,value_mul,value_mul,kxVal_read φ d hd,kxLow_read φ d hd]
  simp only [times,PhysicalKx.read,Pair.ev]
  congr 1
  simp only [kxErrorList,List.map_flatten,List.map_ofFn,List.sum_flatten,List.sum_ofFn,carryProduct,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : 3≤a.val%3+b.val%3 ∨ 2≤a.val/3+b.val/3
  · simp [h,value_mul,kxErrorCell_read φ d hd]
  · have hu : ¬3≤a.val%3+b.val%3 := fun q=>h (Or.inl q)
    have hi : ¬2≤a.val/3+b.val/3 := fun q=>h (Or.inr q)
    simp [h,carry,hu,hi,value_const]
#print axioms kxErrorProduct_read
end D6Tag1FixedDV




