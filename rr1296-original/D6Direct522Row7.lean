import D6Direct522Data
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
theorem cell_7_0:residual 7 0=zero6:=by decide +kernel
theorem cell_7_1:residual 7 1=zero6:=by decide +kernel
theorem cell_7_2:residual 7 2=zero6:=by decide +kernel
theorem cell_7_3:residual 7 3=zero6:=by decide +kernel
theorem cell_7_4:residual 7 4=zero6:=by decide +kernel
theorem cell_7_5:residual 7 5=zero6:=by decide +kernel
theorem cell_7_6:residual 7 6=zero6:=by decide +kernel
theorem cell_7_7:residual 7 7=zero6:=by decide +kernel
theorem cell_7_8:residual 7 8=zero6:=by decide +kernel
theorem cell_7_9:residual 7 9=zero6:=by decide +kernel
theorem cell_7_10:residual 7 10=zero6:=by decide +kernel
theorem cell_7_11:residual 7 11=zero6:=by decide +kernel
theorem cell_7_12:residual 7 12=zero6:=by decide +kernel
theorem cell_7_13:residual 7 13=zero6:=by decide +kernel
theorem cell_7_14:residual 7 14=zero6:=by decide +kernel
theorem cell_7_15:residual 7 15=zero6:=by decide +kernel
theorem cell_7_16:residual 7 16=zero6:=by decide +kernel
theorem cell_7_17:residual 7 17=zero6:=by decide +kernel
theorem cell_7_18:residual 7 18=zero6:=by decide +kernel
theorem cell_7_19:residual 7 19=zero6:=by decide +kernel
theorem cell_7_20:residual 7 20=zero6:=by decide +kernel
theorem cell_7_21:residual 7 21=zero6:=by decide +kernel
theorem cell_7_22:residual 7 22=zero6:=by decide +kernel
theorem cell_7_23:residual 7 23=zero6:=by decide +kernel
theorem row7 (k:Nat)(hk:k<24):residual 7 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_7_0
  · rw [h]; exact cell_7_1
  · rw [h]; exact cell_7_2
  · rw [h]; exact cell_7_3
  · rw [h]; exact cell_7_4
  · rw [h]; exact cell_7_5
  · rw [h]; exact cell_7_6
  · rw [h]; exact cell_7_7
  · rw [h]; exact cell_7_8
  · rw [h]; exact cell_7_9
  · rw [h]; exact cell_7_10
  · rw [h]; exact cell_7_11
  · rw [h]; exact cell_7_12
  · rw [h]; exact cell_7_13
  · rw [h]; exact cell_7_14
  · rw [h]; exact cell_7_15
  · rw [h]; exact cell_7_16
  · rw [h]; exact cell_7_17
  · rw [h]; exact cell_7_18
  · rw [h]; exact cell_7_19
  · rw [h]; exact cell_7_20
  · rw [h]; exact cell_7_21
  · rw [h]; exact cell_7_22
  · rw [h]; exact cell_7_23
#print axioms row7
end D6Direct522Checks
