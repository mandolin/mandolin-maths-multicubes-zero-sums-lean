import D6Direct522Data
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
theorem cell_1_0:residual 1 0=zero6:=by decide +kernel
theorem cell_1_1:residual 1 1=zero6:=by decide +kernel
theorem cell_1_2:residual 1 2=zero6:=by decide +kernel
theorem cell_1_3:residual 1 3=zero6:=by decide +kernel
theorem cell_1_4:residual 1 4=zero6:=by decide +kernel
theorem cell_1_5:residual 1 5=zero6:=by decide +kernel
theorem cell_1_6:residual 1 6=zero6:=by decide +kernel
theorem cell_1_7:residual 1 7=zero6:=by decide +kernel
theorem cell_1_8:residual 1 8=zero6:=by decide +kernel
theorem cell_1_9:residual 1 9=zero6:=by decide +kernel
theorem cell_1_10:residual 1 10=zero6:=by decide +kernel
theorem cell_1_11:residual 1 11=zero6:=by decide +kernel
theorem cell_1_12:residual 1 12=zero6:=by decide +kernel
theorem cell_1_13:residual 1 13=zero6:=by decide +kernel
theorem cell_1_14:residual 1 14=zero6:=by decide +kernel
theorem cell_1_15:residual 1 15=zero6:=by decide +kernel
theorem cell_1_16:residual 1 16=zero6:=by decide +kernel
theorem cell_1_17:residual 1 17=zero6:=by decide +kernel
theorem cell_1_18:residual 1 18=zero6:=by decide +kernel
theorem cell_1_19:residual 1 19=zero6:=by decide +kernel
theorem cell_1_20:residual 1 20=zero6:=by decide +kernel
theorem cell_1_21:residual 1 21=zero6:=by decide +kernel
theorem cell_1_22:residual 1 22=zero6:=by decide +kernel
theorem cell_1_23:residual 1 23=zero6:=by decide +kernel
theorem row1 (k:Nat)(hk:k<24):residual 1 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_1_0
  · rw [h]; exact cell_1_1
  · rw [h]; exact cell_1_2
  · rw [h]; exact cell_1_3
  · rw [h]; exact cell_1_4
  · rw [h]; exact cell_1_5
  · rw [h]; exact cell_1_6
  · rw [h]; exact cell_1_7
  · rw [h]; exact cell_1_8
  · rw [h]; exact cell_1_9
  · rw [h]; exact cell_1_10
  · rw [h]; exact cell_1_11
  · rw [h]; exact cell_1_12
  · rw [h]; exact cell_1_13
  · rw [h]; exact cell_1_14
  · rw [h]; exact cell_1_15
  · rw [h]; exact cell_1_16
  · rw [h]; exact cell_1_17
  · rw [h]; exact cell_1_18
  · rw [h]; exact cell_1_19
  · rw [h]; exact cell_1_20
  · rw [h]; exact cell_1_21
  · rw [h]; exact cell_1_22
  · rw [h]; exact cell_1_23
#print axioms row1
end D6Direct522Checks
