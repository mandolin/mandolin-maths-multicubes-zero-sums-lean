import D6RankTwo539PadCache
namespace D6RankTwo539Cross
open D6RankTwo539Coeff D6RankTwo539PadCache D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def V23 : Six Int:=⟨⟨(-818595771676121628672),(-72771409123620159488),438863220923248410624⟩,⟨0,0,0⟩⟩
def W23 : Six Int:=⟨⟨(-1157618438462622400512),654875520570924990464,394204105495006937088⟩,⟨0,0,0⟩⟩
theorem v23_exact:vxI 23=V23:=by rw [vx_sparse];unfold t0I D6Direct536Data.colAt;rw [D6Direct536Data.c23_exact];decide +kernel
theorem w23_exact:wxI 23=W23:=by rw [wx_sparse];unfold t0I D6Direct536Data.colAt;rw [D6Direct536Data.c23_exact];decide +kernel
theorem cross23 (j:Nat)(hj:j<51):crossI 23 j:=by
 unfold crossI updatedI
 rw [v23_exact,w23_exact,pad13 j hj,pad14 j hj]
 unfold t0I t1I D6Direct536Data.colAt D6Direct539Data.colAt
 rw [D6Direct536Data.c23_exact,D6Direct539Data.c23_exact]
 have h:j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 ∨ j=37 ∨ j=38 ∨ j=39 ∨ j=40 ∨ j=41 ∨ j=42 ∨ j=43 ∨ j=44 ∨ j=45 ∨ j=46 ∨ j=47 ∨ j=48 ∨ j=49 ∨ j=50:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
#print axioms v23_exact
#print axioms w23_exact
#print axioms cross23
end D6RankTwo539Cross
