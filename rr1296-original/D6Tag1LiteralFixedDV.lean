import D6Tag1PhysicalInitResidual
import D6PhysicalQuotient
set_option linter.all false
namespace D6Tag1FixedDV
open Polynomial GammaActualKxLane GammaActualKxUnified GammaActualFixedOneReplay
open D6PhysicalMovingInputs D6FormalActualPorts D6PhysicalQuotient
variable {B K : Type*} [Field K] [CharZero K]
def row (sub mul : B→B→B) (D : Nat→B) (d m : Nat) (s : Nat→B) (k : Nat) : B :=
  if m≤k ∧ k<m+d then sub (s k) (mul (s (d+m)) (D (k-m))) else s k
def dv (sub mul : B→B→B) (D : Nat→B) (d : Nat) (s : Nat→B) : Nat→Nat→B
  | 0 => s
  | n+1 => dv sub mul D d (row sub mul D d n s) n
theorem dv_err_low (sub mul : B→B→B) (read : B→Pair K) (u i q eu ei : K)
    (hs : ∀ a b,read (sub a b)=plus (read a) (neg (read b)))
    (hm : ∀ a b,read (mul a b)=times u i q eu ei (read a) (read b))
    (D s : Nat→B) (DL SL : Nat→Expr K) (d n : Nat)
    (hD : ∀ k<d,read (D k)=(DL k).replay u i q eu ei)
    (hS : ∀ k<d+n,read (s k)=(SL k).replay u i q eu ei)
    (k : Nat) (hk : k<d) :
    read (dv sub mul D d s n k)=(actualDV DL d SL n k).replay u i q eu ei := by
  induction n generalizing s SL with
  | zero => exact hS k (by omega)
  | succ n ih =>
    apply ih (row sub mul D d n s) (monicRow DL d n SL)
    intro j hj
    by_cases h : n≤j
    · have hl : j-n<d := by omega
      simp only [row,monicRow,if_pos h,if_pos (show n≤j ∧ j<n+d by omega),subE,Expr.replay,hs,hm]
      rw [hS j (by omega),hS (d+n) (by omega),hD _ hl]
    · simp only [row,monicRow,if_neg h,if_neg (show ¬(n≤j ∧ j<n+d) by omega)]
      exact hS j (by omega)
theorem dv_map (sub mul : B→B→B) (read : B→K)
    (hs : ∀ a b,read (sub a b)=read a-read b)
    (hm : ∀ a b,read (mul a b)=read a*read b)
    (D s : Nat→B) (d n k : Nat) :
    read (dv sub mul D d s n k)=numDV d (read∘D) n (read∘s) k := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [dv,ih,numDV]
    have he : read∘row sub mul D d n s = numUpdate d n (read∘D) (read∘s) := by
      funext j
      by_cases h : n≤j ∧ j<n+d <;> simp [row,numUpdate,h,hs,hm,mul_comm]
    rw [he]
theorem startupG28_read (sub mul : B→B→B) (read : B→K)
    (hs : ∀ a b,read (sub a b)=read a-read b)
    (hm : ∀ a b,read (mul a b)=read a*read b)
    (D s : Nat→B) (H : K[X]) (hH : H.Monic) (hn : H.natDegree=6)
    (hD : ∀ k,read (D k)=H.coeff k) :
    pref (fun k=>read (dv sub mul D 6 s 28 (6+k))) 28=
      (pref (read∘s) 34)/ₘH := by
  have hdegree : H.degree=6 := by rw [degree_eq_natDegree hH.ne_zero,hn]; rfl
  have he : read∘D=H.coeff := funext hD
  simp only [dv_map sub mul read hs hm,he]
  exact dv_quotient_exact 6 28 H (read∘s) hH hdegree (monic_rejoin H 6 hH hn)
#print axioms dv_err_low
#print axioms startupG28_read
end D6Tag1FixedDV


