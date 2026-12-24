import D6SourceKxWhole
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts GammaActualKxLane GammaActualKxUnified GammaActualFixedOneReplay
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
theorem rawMul_swap (a b:Fin 6→K)(k:Fin 6):rawMul a b k=rawMul b a k:=by
 unfold rawMul
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 have h:rawIndex j i=rawIndex i j:=by apply Fin.ext; simp [rawIndex,add_comm]
 simp only [h,rawFactor,add_comm (j.val%3) (i.val%3),add_comm (j.val/3) (i.val/3)]
 rw [mul_comm (a j) (b i)]
theorem carryProduct_swap (u i eu ei:K)(a b:Fin 6→K):
 carryProduct u i eu ei a b=carryProduct u i eu ei b a:=by
 unfold carryProduct
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j _
 apply Finset.sum_congr rfl
 intro k _
 rw [add_comm (k.val%3) (j.val%3),add_comm (k.val/3) (j.val/3),mul_comm (a k) (b j)]
theorem pairTimes_swap (u i q eu ei:K)(x y:Pair K):
 times u i q eu ei x y=times u i q eu ei y x:=by
 have h:rawMul x.c y.c=rawMul y.c x.c:=funext (rawMul_swap x.c y.c)
 have h2:=carryProduct_swap u i eu ei x.c y.c
 simp only [times,h,h2]
 congr 1
 ring
def sourceKxDV (d:I→A)(u i q eu ei:Cell I A)(D s:Nat→SourceKx I A)(m n k:Nat):SourceKx I A:=
 dv (sourceKxSub d) (fun x y=>sourceKxMul d u i q eu ei y x) D m s n k
theorem sourceKxDV_ordered_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:Cell I A)
 (D s:Nat→SourceKx I A)(DL SL:Nat→Expr K)(m n:Nat)
 (hD:∀ k<m,(D k).read φ d=(DL k).replay (value φ d (toPort u)) (value φ d (toPort i)) (value φ d (toPort q)) (value φ d (toPort eu)) (value φ d (toPort ei)))
 (hS:∀ k<m+n,(s k).read φ d=(SL k).replay (value φ d (toPort u)) (value φ d (toPort i)) (value φ d (toPort q)) (value φ d (toPort eu)) (value φ d (toPort ei))) (k:Nat)(hk:k<m):
 (sourceKxDV d u i q eu ei D s m n k).read φ d=
 (actualDV DL m SL n k).replay (value φ d (toPort u)) (value φ d (toPort i)) (value φ d (toPort q)) (value φ d (toPort eu)) (value φ d (toPort ei)):=by
 exact dv_err_low _ _ (SourceKx.read φ d) _ _ _ _ _ (sourceKxSub_read φ d hd)
  (fun x y=>by rw [sourceKxMul_read φ d hd,pairTimes_swap]) D s DL SL m n hD hS k hk
#print axioms pairTimes_swap
#print axioms sourceKxDV_ordered_read
end AtlasD6SourceCell