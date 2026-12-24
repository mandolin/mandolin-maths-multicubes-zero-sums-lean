import D6Tag1LiteralFixedDV
import D6Tag1LiteralPD
set_option linter.all false
namespace D6Tag1FixedDV
open Polynomial GammaActualKxLane GammaActualKxUnified GammaActualFixedOneReplay
open D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
structure PhysicalKx (I A : Type*) where
  c : Fin 6→Port I A
  e : Port I A
def PhysicalKx.read (φ : A→+*K) (d : I→A) (s : PhysicalKx I A) : Pair K :=
  ⟨value φ d ∘ s.c,value φ d s.e⟩
def kxSub (d : I→A) (a b : PhysicalKx I A) : PhysicalKx I A :=
  ⟨fun j=>pSub d (a.c j) (b.c j),pSub d a.e b.e⟩
theorem kxSub_read (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0) (a b : PhysicalKx I A) :
    (kxSub d a b).read φ d=plus (a.read φ d) (neg (b.read φ d)) := by
  have h (x y : Port I A) : value φ d (pSub d x y)=value φ d x + -value φ d y := by
    rw [value_pSub φ d hd,sub_eq_add_neg]
  simp only [kxSub,PhysicalKx.read,plus,neg,Function.comp_apply,Function.comp_def,h]
def kxMono (u i : Port I A) (j : Fin 6) : Port I A :=
  if j.val=0 then pConst 1 else if j.val=1 then u else if j.val=2 then pMul u u
  else if j.val=3 then i else if j.val=4 then pMul i u else pMul (pMul i u) u
theorem kxMono_read (φ : A→+*K) (d : I→A) (u i : Port I A) (j : Fin 6) :
    value φ d (kxMono u i j)=mon (value φ d u) (value φ d i) j := by
  fin_cases j <;> norm_num [kxMono,mon,value_const,value_mul,pow_two] <;> ring
def kxLow (d : I→A) (u i : Port I A) (a : PhysicalKx I A) :=
  sourceDot d a.c (kxMono u i)
theorem kxLow_read (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (u i : Port I A) (a : PhysicalKx I A) :
    value φ d (kxLow d u i a)=GammaActualKxLane.value (value φ d u) (value φ d i) (a.read φ d).c := by
  rw [kxLow,sourceDot_value φ d hd]
  simp [dotProduct,Function.comp_def,kxMono_read,PhysicalKx.read,GammaActualKxLane.value]
def kxVal (d : I→A) (u i q : Port I A) (a : PhysicalKx I A) :=
  pAdd d (kxLow d u i a) (pMul q a.e)
theorem kxVal_read (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (u i q : Port I A) (a : PhysicalKx I A) :
    value φ d (kxVal d u i q a)=(a.read φ d).ev (value φ d u) (value φ d i) (value φ d q) := by
  rw [kxVal,value_add φ d _ _ hd,value_mul,kxLow_read φ d hd]
  rfl
#print axioms kxSub_read
#print axioms kxVal_read
end D6Tag1FixedDV

