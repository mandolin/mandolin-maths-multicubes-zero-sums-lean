import D6Direct522Data
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
theorem cell_3_0:residual 3 0=zero6:=by decide +kernel
theorem cell_3_1:residual 3 1=zero6:=by decide +kernel
theorem cell_3_2:residual 3 2=zero6:=by decide +kernel
theorem cell_3_3:residual 3 3=zero6:=by decide +kernel
theorem cell_3_4:residual 3 4=zero6:=by decide +kernel
theorem cell_3_5:residual 3 5=zero6:=by decide +kernel
theorem cell_3_6:residual 3 6=zero6:=by decide +kernel
theorem cell_3_7:residual 3 7=zero6:=by decide +kernel
theorem cell_3_8:residual 3 8=zero6:=by decide +kernel
theorem cell_3_9:residual 3 9=zero6:=by decide +kernel
theorem cell_3_10:residual 3 10=zero6:=by decide +kernel
theorem cell_3_11:residual 3 11=zero6:=by decide +kernel
theorem cell_3_12:residual 3 12=zero6:=by decide +kernel
theorem cell_3_13:residual 3 13=zero6:=by decide +kernel
theorem cell_3_14:residual 3 14=zero6:=by decide +kernel
theorem cell_3_15:residual 3 15=zero6:=by decide +kernel
theorem cell_3_16:residual 3 16=zero6:=by decide +kernel
theorem cell_3_17:residual 3 17=zero6:=by decide +kernel
theorem cell_3_18:residual 3 18=zero6:=by decide +kernel
theorem cell_3_19:residual 3 19=zero6:=by decide +kernel
theorem cell_3_20:residual 3 20=zero6:=by decide +kernel
theorem cell_3_21:residual 3 21=zero6:=by decide +kernel
theorem cell_3_22:residual 3 22=zero6:=by decide +kernel
theorem cell_3_23:residual 3 23=zero6:=by decide +kernel
theorem row3 (k:Nat)(hk:k<24):residual 3 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_3_0
  · rw [h]; exact cell_3_1
  · rw [h]; exact cell_3_2
  · rw [h]; exact cell_3_3
  · rw [h]; exact cell_3_4
  · rw [h]; exact cell_3_5
  · rw [h]; exact cell_3_6
  · rw [h]; exact cell_3_7
  · rw [h]; exact cell_3_8
  · rw [h]; exact cell_3_9
  · rw [h]; exact cell_3_10
  · rw [h]; exact cell_3_11
  · rw [h]; exact cell_3_12
  · rw [h]; exact cell_3_13
  · rw [h]; exact cell_3_14
  · rw [h]; exact cell_3_15
  · rw [h]; exact cell_3_16
  · rw [h]; exact cell_3_17
  · rw [h]; exact cell_3_18
  · rw [h]; exact cell_3_19
  · rw [h]; exact cell_3_20
  · rw [h]; exact cell_3_21
  · rw [h]; exact cell_3_22
  · rw [h]; exact cell_3_23
#print axioms row3
end D6Direct522Checks
