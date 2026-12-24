import D6Direct522Data
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
theorem cell_6_0:residual 6 0=zero6:=by decide +kernel
theorem cell_6_1:residual 6 1=zero6:=by decide +kernel
theorem cell_6_2:residual 6 2=zero6:=by decide +kernel
theorem cell_6_3:residual 6 3=zero6:=by decide +kernel
theorem cell_6_4:residual 6 4=zero6:=by decide +kernel
theorem cell_6_5:residual 6 5=zero6:=by decide +kernel
theorem cell_6_6:residual 6 6=zero6:=by decide +kernel
theorem cell_6_7:residual 6 7=zero6:=by decide +kernel
theorem cell_6_8:residual 6 8=zero6:=by decide +kernel
theorem cell_6_9:residual 6 9=zero6:=by decide +kernel
theorem cell_6_10:residual 6 10=zero6:=by decide +kernel
theorem cell_6_11:residual 6 11=zero6:=by decide +kernel
theorem cell_6_12:residual 6 12=zero6:=by decide +kernel
theorem cell_6_13:residual 6 13=zero6:=by decide +kernel
theorem cell_6_14:residual 6 14=zero6:=by decide +kernel
theorem cell_6_15:residual 6 15=zero6:=by decide +kernel
theorem cell_6_16:residual 6 16=zero6:=by decide +kernel
theorem cell_6_17:residual 6 17=zero6:=by decide +kernel
theorem cell_6_18:residual 6 18=zero6:=by decide +kernel
theorem cell_6_19:residual 6 19=zero6:=by decide +kernel
theorem cell_6_20:residual 6 20=zero6:=by decide +kernel
theorem cell_6_21:residual 6 21=zero6:=by decide +kernel
theorem cell_6_22:residual 6 22=zero6:=by decide +kernel
theorem cell_6_23:residual 6 23=zero6:=by decide +kernel
theorem row6 (k:Nat)(hk:k<24):residual 6 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_6_0
  · rw [h]; exact cell_6_1
  · rw [h]; exact cell_6_2
  · rw [h]; exact cell_6_3
  · rw [h]; exact cell_6_4
  · rw [h]; exact cell_6_5
  · rw [h]; exact cell_6_6
  · rw [h]; exact cell_6_7
  · rw [h]; exact cell_6_8
  · rw [h]; exact cell_6_9
  · rw [h]; exact cell_6_10
  · rw [h]; exact cell_6_11
  · rw [h]; exact cell_6_12
  · rw [h]; exact cell_6_13
  · rw [h]; exact cell_6_14
  · rw [h]; exact cell_6_15
  · rw [h]; exact cell_6_16
  · rw [h]; exact cell_6_17
  · rw [h]; exact cell_6_18
  · rw [h]; exact cell_6_19
  · rw [h]; exact cell_6_20
  · rw [h]; exact cell_6_21
  · rw [h]; exact cell_6_22
  · rw [h]; exact cell_6_23
#print axioms row6
end D6Direct522Checks
