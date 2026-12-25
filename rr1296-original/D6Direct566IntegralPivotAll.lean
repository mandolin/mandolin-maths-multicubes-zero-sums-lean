import D6Direct566IntegralPivotBlock0
import D6Direct566IntegralPivotBlock1
import D6Direct566IntegralPivotBlock2
import D6Direct566IntegralPivotBlock3
import D6Direct566IntegralPivotBlock4
import D6Direct566IntegralPivotBlock5
import D6Direct566IntegralPivotBlock6
import D6Direct566IntegralPivotBlock7
import D6Direct566IntegralPivotBlock8
import D6Direct566IntegralPivotBlock9
import D6Direct566IntegralPivotBlock10
namespace D6Direct566IntegralPivotAll
open D6Direct566IntegralPivotData D6DirectWeightedBasisCore D6InjectiveRing
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
theorem all_left (r c:Nat)(hr:r<33)(hc:c<33):leftDot r c=diag r c:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=27 ∨ r=28 ∨ r=29 ∨ r=30 ∨ r=31 ∨ r=32:=by omega
 rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h];exact D6Direct566IntegralPivotBlock0.left0 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock0.left1 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock0.left2 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock1.left3 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock1.left4 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock1.left5 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock2.left6 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock2.left7 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock2.left8 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock3.left9 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock3.left10 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock3.left11 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock4.left12 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock4.left13 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock4.left14 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock5.left15 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock5.left16 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock5.left17 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock6.left18 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock6.left19 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock6.left20 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock7.left21 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock7.left22 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock7.left23 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock8.left24 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock8.left25 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock8.left26 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock9.left27 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock9.left28 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock9.left29 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock10.left30 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock10.left31 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock10.left32 ⟨c,hc⟩
#print axioms all_left
theorem all_right (r c:Nat)(hr:r<33)(hc:c<33):rightDot r c=diag r c:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=27 ∨ r=28 ∨ r=29 ∨ r=30 ∨ r=31 ∨ r=32:=by omega
 rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h];exact D6Direct566IntegralPivotBlock0.right0 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock0.right1 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock0.right2 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock1.right3 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock1.right4 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock1.right5 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock2.right6 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock2.right7 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock2.right8 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock3.right9 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock3.right10 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock3.right11 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock4.right12 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock4.right13 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock4.right14 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock5.right15 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock5.right16 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock5.right17 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock6.right18 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock6.right19 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock6.right20 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock7.right21 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock7.right22 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock7.right23 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock8.right24 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock8.right25 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock8.right26 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock9.right27 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock9.right28 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock9.right29 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock10.right30 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock10.right31 ⟨c,hc⟩
 · rw [h];exact D6Direct566IntegralPivotBlock10.right32 ⟨c,hc⟩
#print axioms all_right
theorem eval_diag {S:Type}[Lean.Grind.CommRing S](e:Emb Int S)(u i:S)(r c:Nat):
 eval6 u i (map6 e (diag r c))=if r=c then e.f D else 0:=by
 unfold diag
 split
 · simp [map6,map3,eval6,eval3,zero3,e.zero];grind
 · rw [map6_zero,eval6_zero]
theorem eval_left {S:Type}[Lean.Grind.CommRing S](e:Emb Int S)(u i:S)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<33)(hc:c<33):
 scalarRow ((CRow r).map (fun z=>(z.1,map6 e z.2))) (fun j=>e.f (oneScale j)) (fun j=>map6 e (A j c)) u i=if r=c then e.f D else 0:=by
 rw [←rowDot_eval _ _ _ u i hu hi,←rowDot_map]
 change eval6 u i (map6 e (leftDot r c))=_
 rw [all_left r c hr hc,eval_diag]
theorem eval_right {S:Type}[Lean.Grind.CommRing S](e:Emb Int S)(u i:S)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<33)(hc:c<33):
 scalarRow (((ARow r).filter (fun z=>decide (z.1<33))).map (fun z=>(z.1,map6 e z.2))) (fun j=>e.f (oneScale j)) (fun j=>map6 e (C j c)) u i=if r=c then e.f D else 0:=by
 rw [←rowDot_eval _ _ _ u i hu hi,←rowDot_map]
 change eval6 u i (map6 e (rightDot r c))=_
 rw [all_right r c hr hc,eval_diag]
#print axioms eval_diag
#print axioms eval_left
#print axioms eval_right
end D6Direct566IntegralPivotAll
