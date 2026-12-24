import D6RankTwo539Cross0
import D6RankTwo539Pair1
import D6RankTwo539Pair3
import D6RankTwo539Pair5
import D6RankTwo539Pair7
import D6RankTwo539Pair9
import D6RankTwo539Pair11
import D6RankTwo539Pair13
import D6RankTwo539Pair15
import D6RankTwo539Pair17
import D6RankTwo539Pair19
import D6RankTwo539Pair21
import D6RankTwo539Cross23
namespace D6RankTwo539CrossAll
open D6RankTwo539Cross D6RankTwo539Coeff D6RankTwo539Transport D6RankTwo539Base D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
theorem cross_all (k j:Nat)(hk:k<24)(hj:j<51):crossI k j:=by
 have H:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H];exact cross0 j hj
 · rw [H];exact cross1 j hj
 · rw [H];exact cross2 j hj
 · rw [H];exact cross3 j hj
 · rw [H];exact cross4 j hj
 · rw [H];exact cross5 j hj
 · rw [H];exact cross6 j hj
 · rw [H];exact cross7 j hj
 · rw [H];exact cross8 j hj
 · rw [H];exact cross9 j hj
 · rw [H];exact cross10 j hj
 · rw [H];exact cross11 j hj
 · rw [H];exact cross12 j hj
 · rw [H];exact cross13 j hj
 · rw [H];exact cross14 j hj
 · rw [H];exact cross15 j hj
 · rw [H];exact cross16 j hj
 · rw [H];exact cross17 j hj
 · rw [H];exact cross18 j hj
 · rw [H];exact cross19 j hj
 · rw [H];exact cross20 j hj
 · rw [H];exact cross21 j hj
 · rw [H];exact cross22 j hj
 · rw [H];exact cross23 j hj
theorem actual_physical_kernel {K:Type}[Lean.Grind.Field K](e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<27)(hk:k<24):
 sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct539Source.sourceRow r j))*physical e u i k j))=0:=by
 apply source_kernel539_of_cross e u i hu hi k r hk hr
 intro j hj
 exact eval_cross e u i hu hi k j (cross_all k j hk hj)
#print axioms cross_all
#print axioms actual_physical_kernel
end D6RankTwo539CrossAll
