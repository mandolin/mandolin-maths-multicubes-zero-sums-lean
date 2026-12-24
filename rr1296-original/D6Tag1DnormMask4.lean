import D6Tag1DnormActualXorError
import Mathlib.Data.Nat.Bitwise
namespace D6Tag1DnormActual
def onBit (n j : Nat) := n.testBit j
def maskProd {S : Type*} [One S] [Mul S] (t : Fin 4→S) (k : Nat) : S :=
  (if onBit k 0 then t 0 else 1)*(if onBit k 1 then t 1 else 1)*
  (if onBit k 2 then t 2 else 1)*(if onBit k 3 then t 3 else 1)
theorem lane {S : Type*} [CommRing S] (a b : Bool) (t : S) :
    (if a then t else 1)*(if b then t else 1)=
    (if a && b then t else 1)^2*(if Bool.xor a b then t else 1) := by
  cases a <;> cases b <;> simp [Bool.xor,pow_two]
theorem tau_maskProd_mul {S : Type*} [CommRing S] (t : Fin 4→S) (i j : Nat) :
    maskProd t i * maskProd t j = (maskProd t (i &&& j))^2 * maskProd t (i ^^^ j) := by
  unfold maskProd onBit
  simp only [Nat.testBit_and, Nat.testBit_xor]
  calc
    _ = ((if i.testBit 0 then t 0 else 1)*(if j.testBit 0 then t 0 else 1))*
        ((if i.testBit 1 then t 1 else 1)*(if j.testBit 1 then t 1 else 1))*
        ((if i.testBit 2 then t 2 else 1)*(if j.testBit 2 then t 2 else 1))*
        ((if i.testBit 3 then t 3 else 1)*(if j.testBit 3 then t 3 else 1)) := by ring
    _ = _ := by rw [lane,lane,lane,lane]; ring
/-- Actual errors.extend builds the 16-entry mask table by activating one more bit. -/
def maskErr {S : Type*} [CommRing S] (t δ n : Nat→S) : Nat→Nat→S
  | 0, _ => 0
  | k+1, m => if m.testBit k then
     extendErr (maskErr t δ n k m) (δ k)
      ((List.range k).foldl (fun p j=>if m.testBit j then p*t j else p) 1) (n k)
    else maskErr t δ n k m
theorem maskErr_zero {S : Type*} [CommRing S] (t δ n : Nat→S) (k : Nat) :
    maskErr t δ n k 0=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [maskErr,ih]
#print axioms tau_maskProd_mul
#print axioms maskErr_zero
end D6Tag1DnormActual
