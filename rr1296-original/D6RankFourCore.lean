import D6RankTwoCore
namespace D6RankFourCore
open D6RankTwoCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
def detUpd (js:List Nat)(C:Nat→Nat→K)(p q:Nat)(v w:Nat→K)(d:K):K:=
 det2 (b11 js d C p v) (b12 js C q v) (b21 js C p w) (b22 js d C q w)
def scaleUpd (js:List Nat)(C:Nat→Nat→K)(p q:Nat)(v w:Nat→K)(d:K):K:=d*detUpd js C p q v w d
def updateFour (A:Nat→Nat→K)(p q s t:Nat)(v w x y:Nat→K):Nat→Nat→K:=
 update (update A p q v w) s t x y
def inverseFour (js:List Nat)(C:Nat→Nat→K)(p q s t:Nat)(v w x y:Nat→K)(d:K):Nat→Nat→K:=
 updateInverse js (updateInverse js C p q v w d) s t x y (scaleUpd js C p q v w d)
def scaleFour (js:List Nat)(C:Nat→Nat→K)(p q s t:Nat)(v w x y:Nat→K)(d:K):K:=
 scaleUpd js (updateInverse js C p q v w d) s t x y (scaleUpd js C p q v w d)
theorem inverseFour_left (js:List Nat)(hn:js.Nodup)(A C:Nat→Nat→K)(d:K)
 (hCA:∀r∈js,∀c∈js,dot js (C r) (fun j=>A j c)=d*δ r c)
 (p q s t:Nat)(hp:p∈js)(hq:q∈js)(hs:s∈js)(ht:t∈js)(v w x y:Nat→K)
 (r c:Nat)(hr:r∈js)(hc:c∈js):
 dot js (inverseFour js C p q s t v w x y d r) (fun j=>updateFour A p q s t v w x y j c)
   =scaleFour js C p q s t v w x y d*δ r c:=by
 unfold inverseFour updateFour scaleFour scaleUpd detUpd
 apply inverse_left js hn _ _ _ _ s t hs ht x y r c hr hc
 intro a ha b hb
 exact inverse_left js hn A C d hCA p q hp hq v w a b ha hb
theorem inverseFour_right (js:List Nat)(A C:Nat→Nat→K)(d:K)
 (hAC:∀r∈js,∀c∈js,dot js (A r) (fun j=>C j c)=d*δ r c)
 (p q s t:Nat)(hp:p∈js)(hq:q∈js)(hs:s∈js)(ht:t∈js)(hpq:p≠q)(hst:s≠t)(v w x y:Nat→K)
 (r c:Nat)(hr:r∈js)(hc:c∈js):
 dot js (updateFour A p q s t v w x y r) (fun j=>inverseFour js C p q s t v w x y d j c)
   =scaleFour js C p q s t v w x y d*δ r c:=by
 unfold inverseFour updateFour scaleFour scaleUpd detUpd
 apply inverse_right js _ _ _ _ s t hs ht hst x y r c hr hc
 intro a ha b hb
 exact inverse_right js A C d hAC p q hp hq hpq v w a b ha hb
#print axioms inverseFour_left
#print axioms inverseFour_right
end D6RankFourCore
