import D6Direct522Data
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
theorem cell_8_0:residual 8 0=zero6:=by decide +kernel
theorem cell_8_1:residual 8 1=zero6:=by decide +kernel
theorem cell_8_2:residual 8 2=zero6:=by decide +kernel
theorem cell_8_3:residual 8 3=zero6:=by decide +kernel
theorem cell_8_4:residual 8 4=zero6:=by decide +kernel
theorem cell_8_5:residual 8 5=zero6:=by decide +kernel
theorem cell_8_6:residual 8 6=zero6:=by decide +kernel
theorem cell_8_7:residual 8 7=zero6:=by decide +kernel
theorem cell_8_8:residual 8 8=zero6:=by decide +kernel
theorem cell_8_9:residual 8 9=zero6:=by decide +kernel
theorem cell_8_10:residual 8 10=zero6:=by decide +kernel
theorem cell_8_11:residual 8 11=zero6:=by decide +kernel
theorem cell_8_12:residual 8 12=zero6:=by decide +kernel
theorem cell_8_13:residual 8 13=zero6:=by decide +kernel
theorem cell_8_14:residual 8 14=zero6:=by decide +kernel
theorem cell_8_15:residual 8 15=zero6:=by decide +kernel
theorem cell_8_16:residual 8 16=zero6:=by decide +kernel
theorem cell_8_17:residual 8 17=zero6:=by decide +kernel
theorem cell_8_18:residual 8 18=zero6:=by decide +kernel
theorem cell_8_19:residual 8 19=zero6:=by decide +kernel
theorem cell_8_20:residual 8 20=zero6:=by decide +kernel
theorem cell_8_21:residual 8 21=zero6:=by decide +kernel
theorem cell_8_22:residual 8 22=zero6:=by decide +kernel
theorem cell_8_23:residual 8 23=zero6:=by decide +kernel
theorem row8 (k:Nat)(hk:k<24):residual 8 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_8_0
  · rw [h]; exact cell_8_1
  · rw [h]; exact cell_8_2
  · rw [h]; exact cell_8_3
  · rw [h]; exact cell_8_4
  · rw [h]; exact cell_8_5
  · rw [h]; exact cell_8_6
  · rw [h]; exact cell_8_7
  · rw [h]; exact cell_8_8
  · rw [h]; exact cell_8_9
  · rw [h]; exact cell_8_10
  · rw [h]; exact cell_8_11
  · rw [h]; exact cell_8_12
  · rw [h]; exact cell_8_13
  · rw [h]; exact cell_8_14
  · rw [h]; exact cell_8_15
  · rw [h]; exact cell_8_16
  · rw [h]; exact cell_8_17
  · rw [h]; exact cell_8_18
  · rw [h]; exact cell_8_19
  · rw [h]; exact cell_8_20
  · rw [h]; exact cell_8_21
  · rw [h]; exact cell_8_22
  · rw [h]; exact cell_8_23
#print axioms row8
end D6Direct522Checks
