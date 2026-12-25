import D6Short544Col0
import D6Short544Cols1
import D6Short544Cols4
import D6Short544Cols7
import D6Short544Cols10
import D6Short544Cols13
import D6Short544Cols16
import D6Short544Cols19
import D6Short544Cols22
namespace D6Short544All
open D6Short544Coeff D6Short544Checks D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem j_all (k:Nat)(hk:k<24):jI k=J k:=by
 have H:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H];exact j_0
 · rw [H];exact j_1
 · rw [H];exact j_2
 · rw [H];exact j_3
 · rw [H];exact j_4
 · rw [H];exact j_5
 · rw [H];exact j_6
 · rw [H];exact j_7
 · rw [H];exact j_8
 · rw [H];exact j_9
 · rw [H];exact j_10
 · rw [H];exact j_11
 · rw [H];exact j_12
 · rw [H];exact j_13
 · rw [H];exact j_14
 · rw [H];exact j_15
 · rw [H];exact j_16
 · rw [H];exact j_17
 · rw [H];exact j_18
 · rw [H];exact j_19
 · rw [H];exact j_20
 · rw [H];exact j_21
 · rw [H];exact j_22
 · rw [H];exact j_23
#print axioms j_all
theorem cross_all (k j:Nat)(hk:k<24)(hj:j<45):shortL k j=shortR k j:=by
 have H:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H];exact cross0 ⟨j,hj⟩
 · rw [H];exact cross1 ⟨j,hj⟩
 · rw [H];exact cross2 ⟨j,hj⟩
 · rw [H];exact cross3 ⟨j,hj⟩
 · rw [H];exact cross4 ⟨j,hj⟩
 · rw [H];exact cross5 ⟨j,hj⟩
 · rw [H];exact cross6 ⟨j,hj⟩
 · rw [H];exact cross7 ⟨j,hj⟩
 · rw [H];exact cross8 ⟨j,hj⟩
 · rw [H];exact cross9 ⟨j,hj⟩
 · rw [H];exact cross10 ⟨j,hj⟩
 · rw [H];exact cross11 ⟨j,hj⟩
 · rw [H];exact cross12 ⟨j,hj⟩
 · rw [H];exact cross13 ⟨j,hj⟩
 · rw [H];exact cross14 ⟨j,hj⟩
 · rw [H];exact cross15 ⟨j,hj⟩
 · rw [H];exact cross16 ⟨j,hj⟩
 · rw [H];exact cross17 ⟨j,hj⟩
 · rw [H];exact cross18 ⟨j,hj⟩
 · rw [H];exact cross19 ⟨j,hj⟩
 · rw [H];exact cross20 ⟨j,hj⟩
 · rw [H];exact cross21 ⟨j,hj⟩
 · rw [H];exact cross22 ⟨j,hj⟩
 · rw [H];exact cross23 ⟨j,hj⟩
#print axioms cross_all
end D6Short544All
