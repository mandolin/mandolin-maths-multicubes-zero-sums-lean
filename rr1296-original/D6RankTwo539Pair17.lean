import D6RankTwo539PadCache
namespace D6RankTwo539Cross
open D6RankTwo539Coeff D6RankTwo539PadCache D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def V17 : Six Int:=⟨⟨(-2968284914327224320),3388483543202529280,1068076087777951744⟩,⟨0,0,0⟩⟩
def W17 : Six Int:=⟨⟨(-466406439550451712),4023697515065114624,(-1765282329791954944)⟩,⟨0,0,0⟩⟩
theorem v17_exact:vxI 17=V17:=by rw [vx_sparse];unfold t0I D6Direct536Data.colAt;rw [D6Direct536Data.c17_exact];decide +kernel
theorem w17_exact:wxI 17=W17:=by rw [wx_sparse];unfold t0I D6Direct536Data.colAt;rw [D6Direct536Data.c17_exact];decide +kernel
theorem cross17 (j:Nat)(hj:j<51):crossI 17 j:=by
 unfold crossI updatedI
 rw [v17_exact,w17_exact,pad13 j hj,pad14 j hj]
 unfold t0I t1I D6Direct536Data.colAt D6Direct539Data.colAt
 rw [D6Direct536Data.c17_exact,D6Direct539Data.c17_exact]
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
#print axioms v17_exact
#print axioms w17_exact
#print axioms cross17


def V18 : Six Int:=⟨⟨(-15059271675432927232),2738033701426823168,4744764668833955840⟩,⟨0,0,0⟩⟩
def W18 : Six Int:=⟨⟨(-11187588910091337728),7072956313831997440,427408586163355648⟩,⟨0,0,0⟩⟩
theorem v18_exact:vxI 18=V18:=by rw [vx_sparse];unfold t0I D6Direct536Data.colAt;rw [D6Direct536Data.c18_exact];decide +kernel
theorem w18_exact:wxI 18=W18:=by rw [wx_sparse];unfold t0I D6Direct536Data.colAt;rw [D6Direct536Data.c18_exact];decide +kernel
theorem cross18 (j:Nat)(hj:j<51):crossI 18 j:=by
 unfold crossI updatedI
 rw [v18_exact,w18_exact,pad13 j hj,pad14 j hj]
 unfold t0I t1I D6Direct536Data.colAt D6Direct539Data.colAt
 rw [D6Direct536Data.c18_exact,D6Direct539Data.c18_exact]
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
#print axioms v18_exact
#print axioms w18_exact
#print axioms cross18
end D6RankTwo539Cross
