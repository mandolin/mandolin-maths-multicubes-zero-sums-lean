import D6Direct522Data
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
theorem cell_5_0:residual 5 0=zero6:=by decide +kernel
theorem cell_5_1:residual 5 1=zero6:=by decide +kernel
theorem cell_5_2:residual 5 2=zero6:=by decide +kernel
theorem cell_5_3:residual 5 3=zero6:=by decide +kernel
theorem cell_5_4:residual 5 4=zero6:=by decide +kernel
theorem cell_5_5:residual 5 5=zero6:=by decide +kernel
theorem cell_5_6:residual 5 6=zero6:=by decide +kernel
theorem cell_5_7:residual 5 7=zero6:=by decide +kernel
theorem cell_5_8:residual 5 8=zero6:=by decide +kernel
theorem cell_5_9:residual 5 9=zero6:=by decide +kernel
theorem cell_5_10:residual 5 10=zero6:=by decide +kernel
theorem cell_5_11:residual 5 11=zero6:=by decide +kernel
theorem cell_5_12:residual 5 12=zero6:=by decide +kernel
theorem cell_5_13:residual 5 13=zero6:=by decide +kernel
theorem cell_5_14:residual 5 14=zero6:=by decide +kernel
theorem cell_5_15:residual 5 15=zero6:=by decide +kernel
theorem cell_5_16:residual 5 16=zero6:=by decide +kernel
theorem cell_5_17:residual 5 17=zero6:=by decide +kernel
theorem cell_5_18:residual 5 18=zero6:=by decide +kernel
theorem cell_5_19:residual 5 19=zero6:=by decide +kernel
theorem cell_5_20:residual 5 20=zero6:=by decide +kernel
theorem cell_5_21:residual 5 21=zero6:=by decide +kernel
theorem cell_5_22:residual 5 22=zero6:=by decide +kernel
theorem cell_5_23:residual 5 23=zero6:=by decide +kernel
theorem row5 (k:Nat)(hk:k<24):residual 5 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_5_0
  · rw [h]; exact cell_5_1
  · rw [h]; exact cell_5_2
  · rw [h]; exact cell_5_3
  · rw [h]; exact cell_5_4
  · rw [h]; exact cell_5_5
  · rw [h]; exact cell_5_6
  · rw [h]; exact cell_5_7
  · rw [h]; exact cell_5_8
  · rw [h]; exact cell_5_9
  · rw [h]; exact cell_5_10
  · rw [h]; exact cell_5_11
  · rw [h]; exact cell_5_12
  · rw [h]; exact cell_5_13
  · rw [h]; exact cell_5_14
  · rw [h]; exact cell_5_15
  · rw [h]; exact cell_5_16
  · rw [h]; exact cell_5_17
  · rw [h]; exact cell_5_18
  · rw [h]; exact cell_5_19
  · rw [h]; exact cell_5_20
  · rw [h]; exact cell_5_21
  · rw [h]; exact cell_5_22
  · rw [h]; exact cell_5_23
#print axioms row5
end D6Direct522Checks
