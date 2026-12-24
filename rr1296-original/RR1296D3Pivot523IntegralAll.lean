import RR1296D3Pivot523IntegralBlock0
import RR1296D3Pivot523IntegralBlock1
import RR1296D3Pivot523IntegralBlock2
import RR1296D3Pivot523IntegralBlock3
import RR1296D3Pivot523IntegralBlock4
import RR1296D3Pivot523IntegralBlock5
namespace RR1296D3Pivot523IntegralAll
open RR1296D3Pivot523IntegralData D6DirectWeightedBasisCore D6InjectiveRing
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
theorem all_left (r c:Nat)(hr:r<18)(hc:c<18):leftDot r c=diag r c := by
  have H : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h];exact RR1296D3Pivot523IntegralBlock0.left0 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock0.left1 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock0.left2 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock1.left3 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock1.left4 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock1.left5 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock2.left6 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock2.left7 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock2.left8 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock3.left9 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock3.left10 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock3.left11 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock4.left12 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock4.left13 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock4.left14 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock5.left15 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock5.left16 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock5.left17 ⟨c,hc⟩
theorem all_right (r c:Nat)(hr:r<18)(hc:c<18):rightDot r c=diag r c := by
  have H : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h];exact RR1296D3Pivot523IntegralBlock0.right0 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock0.right1 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock0.right2 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock1.right3 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock1.right4 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock1.right5 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock2.right6 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock2.right7 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock2.right8 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock3.right9 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock3.right10 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock3.right11 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock4.right12 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock4.right13 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock4.right14 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock5.right15 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock5.right16 ⟨c,hc⟩
  · rw [h];exact RR1296D3Pivot523IntegralBlock5.right17 ⟨c,hc⟩

theorem eval_diag {K:Type}[Lean.Grind.CommRing K](e:Emb Int K)(u i:K)(r c:Nat):
    eval6 u i (map6 e (diag r c)) = if r=c then e.f D else 0 := by
  unfold diag
  split
  · simp [map6,map3,eval6,eval3,zero3,e.zero];grind
  · rw [map6_zero,eval6_zero]
  
/-- Actual C*A and A*C sparse products hold in every commutative ring
    with the two root relations after an exact coefficient embedding.
    This reuses all numeric row certificates and does no new matrix search. -/
theorem eval_left {K:Type}[Lean.Grind.CommRing K](e:Emb Int K)(u i:K)
    (hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<18)(hc:c<18):
    scalarRow ((CRow r).map (fun z=>(z.1,map6 e z.2)))
      (fun j=>e.f (oneScale j)) (fun j=>map6 e (A j c)) u i =
        if r=c then e.f D else 0 := by
  rw [←rowDot_eval _ _ _ u i hu hi,←rowDot_map]
  change eval6 u i (map6 e (leftDot r c))=_
  rw [all_left r c hr hc,eval_diag]
theorem eval_right {K:Type}[Lean.Grind.CommRing K](e:Emb Int K)(u i:K)
    (hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<18)(hc:c<18):
    scalarRow (((ARow r).filter (fun z=>decide (z.1<18))).map (fun z=>(z.1,map6 e z.2)))
      (fun j=>e.f (oneScale j)) (fun j=>map6 e (C j c)) u i =
        if r=c then e.f D else 0 := by
  rw [←rowDot_eval _ _ _ u i hu hi,←rowDot_map]
  change eval6 u i (map6 e (rightDot r c))=_
  rw [all_right r c hr hc,eval_diag]
#print axioms all_left
#print axioms all_right
#print axioms eval_diag
#print axioms eval_left
#print axioms eval_right
end RR1296D3Pivot523IntegralAll
