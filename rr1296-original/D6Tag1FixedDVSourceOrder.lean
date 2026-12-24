import D6Tag1LiteralFixedDV
set_option linter.all false
namespace D6Tag1FixedDV
open GammaActualKxLane GammaActualKxUnified GammaActualFixedOneReplay
variable {K : Type*} [Field K] [CharZero K]
theorem actualTimes_comm (u i q eu ei : K) (a b : Pair K) :
    times u i q eu ei a b=times u i q eu ei b a := by
  have hc : rawMul a.c b.c=rawMul b.c a.c := by
    funext k
    unfold rawMul
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    simp [rawIndex,rawFactor,add_comm,mul_comm]
  have he : carryProduct u i eu ei a.c b.c=carryProduct u i eu ei b.c a.c := by
    unfold carryProduct
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    simp [add_comm,mul_comm]
  unfold times
  rw [hc,he]
  congr 1
  ring
variable {B : Type*}
def sourceDV (sub mul : B→B→B) (D : Nat→B) (d : Nat) (src : Nat→B) (n : Nat) : Nat→B :=
  dv sub (fun x y=>mul y x) D d src n
theorem sourceDV_err_low (sub mul : B→B→B) (read : B→Pair K) (u i q eu ei : K)
    (hs : ∀ a b,read (sub a b)=plus (read a) (neg (read b)))
    (hm : ∀ a b,read (mul a b)=times u i q eu ei (read a) (read b))
    (D s : Nat→B) (DL SL : Nat→Expr K) (d n : Nat)
    (hD : ∀ k<d,read (D k)=(DL k).replay u i q eu ei)
    (hS : ∀ k<d+n,read (s k)=(SL k).replay u i q eu ei)
    (k : Nat) (hk : k<d) :
    read (sourceDV sub mul D d s n k)=(actualDV DL d SL n k).replay u i q eu ei :=
  dv_err_low sub (fun x y=>mul y x) read u i q eu ei hs
    (fun a b=>(hm b a).trans (actualTimes_comm u i q eu ei _ _)) D s DL SL d n hD hS k hk
#print axioms sourceDV_err_low
end D6Tag1FixedDV

