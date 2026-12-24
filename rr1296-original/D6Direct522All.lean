import D6Direct522Row0
import D6Direct522Row1
import D6Direct522Row2
import D6Direct522Row3
import D6Direct522Row4
import D6Direct522Row5
import D6Direct522Row6
import D6Direct522Row7
import D6Direct522Row8
import D6Direct522SlimRow9
import D6Direct522SlimRow10
import D6Direct522SlimRow11
import D6Direct522SlimRow12
import D6Direct522SlimRow13
import D6Direct522SlimRow14
import D6Direct522SlimRow15
import D6Direct522SlimRow16
import D6Direct522SlimRow17
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore D6InjectiveRing
set_option maxRecDepth 30000
theorem direct522_all (r k:Nat)(hr:r<18)(hk:k<24):residual r k=zero6:=by
  have H : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h];exact row0 k hk
  · rw [h];exact row1 k hk
  · rw [h];exact row2 k hk
  · rw [h];exact row3 k hk
  · rw [h];exact row4 k hk
  · rw [h];exact row5 k hk
  · rw [h];exact row6 k hk
  · rw [h];exact row7 k hk
  · rw [h];exact row8 k hk
  · rw [h];exact row9 k hk
  · rw [h];exact row10 k hk
  · rw [h];exact row11 k hk
  · rw [h];exact row12 k hk
  · rw [h];exact row13 k hk
  · rw [h];exact row14 k hk
  · rw [h];exact row15 k hk
  · rw [h];exact row16 k hk
  · rw [h];exact row17 k hk
theorem direct522_any_commRing {S:Type}[Lean.Grind.CommRing S](e:Emb Int S)(u i:S)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<18)(hk:k<24):
 scalarRow ((rows[r]?.getD []).map (fun z=>(z.1,map6 e z.2))) (fun j=>e.f (weightAt j)) (fun j=>map6 e (colAt j k)) u i=0:=
 certified_weighted_row e (rows[r]?.getD []) weightAt (fun j=>colAt j k) (direct522_all r k hr hk) u i hu hi
#print axioms direct522_all
#print axioms direct522_any_commRing
end D6Direct522Checks
