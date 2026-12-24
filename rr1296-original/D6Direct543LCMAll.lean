import D6Direct543LCM
namespace D6Direct543LCMAll
open D6Direct543Data D6Direct543LCM D6DirectWeightedBasisCore
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem lc_positive (k:Nat)(hk:k<24):0<lc[k]?.getD 0:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
theorem minimal_lc (k:Nat)(hk:k<24)(m:Int)
 (hclear:∀j s:Nat,j<45→s<6→lc[k]?.getD 0∣m*D6Direct523LCM.coord (colAt j k) s):lc[k]?.getD 0∣m:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert0 (hclear 13 1 (by decide) (by decide)) (hclear 13 1 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert1 (hclear 13 1 (by decide) (by decide)) (hclear 13 1 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert2 (hclear 12 0 (by decide) (by decide)) (hclear 12 0 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert3 (hclear 13 0 (by decide) (by decide)) (hclear 13 0 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert4 (hclear 13 1 (by decide) (by decide)) (hclear 13 1 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert5 (hclear 26 0 (by decide) (by decide)) (hclear 11 2 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert6 (hclear 27 0 (by decide) (by decide)) (hclear 12 2 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert7 (hclear 28 0 (by decide) (by decide)) (hclear 12 0 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert8 (hclear 29 0 (by decide) (by decide)) (hclear 13 0 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert9 (hclear 30 0 (by decide) (by decide)) (hclear 12 2 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert10 (hclear 31 0 (by decide) (by decide)) (hclear 12 1 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert11 (hclear 13 2 (by decide) (by decide)) (hclear 13 2 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert12 (hclear 13 2 (by decide) (by decide)) (hclear 13 2 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert13 (hclear 13 0 (by decide) (by decide)) (hclear 13 0 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert14 (hclear 13 2 (by decide) (by decide)) (hclear 13 2 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert15 (hclear 13 2 (by decide) (by decide)) (hclear 13 2 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert16 (hclear 37 0 (by decide) (by decide)) (hclear 12 2 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert17 (hclear 38 0 (by decide) (by decide)) (hclear 12 1 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert18 (hclear 39 0 (by decide) (by decide)) (hclear 13 1 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert19 (hclear 40 0 (by decide) (by decide)) (hclear 9 1 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert20 (hclear 41 0 (by decide) (by decide)) (hclear 12 2 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert21 (hclear 42 0 (by decide) (by decide)) (hclear 13 0 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert22 (hclear 43 0 (by decide) (by decide)) (hclear 10 1 (by decide) (by decide))
 · subst k
   exact D6Direct523LCM.minimal_of_bezout _ _ _ _ _ _ _ cert23 (hclear 44 0 (by decide) (by decide)) (hclear 12 0 (by decide) (by decide))
#print axioms lc_positive
#print axioms minimal_lc
end D6Direct543LCMAll
