import D6Direct522Data
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
theorem cell_2_0:residual 2 0=zero6:=by decide +kernel
theorem cell_2_1:residual 2 1=zero6:=by decide +kernel
theorem cell_2_2:residual 2 2=zero6:=by decide +kernel
theorem cell_2_3:residual 2 3=zero6:=by decide +kernel
theorem cell_2_4:residual 2 4=zero6:=by decide +kernel
theorem cell_2_5:residual 2 5=zero6:=by decide +kernel
theorem cell_2_6:residual 2 6=zero6:=by decide +kernel
theorem cell_2_7:residual 2 7=zero6:=by decide +kernel
theorem cell_2_8:residual 2 8=zero6:=by decide +kernel
theorem cell_2_9:residual 2 9=zero6:=by decide +kernel
theorem cell_2_10:residual 2 10=zero6:=by decide +kernel
theorem cell_2_11:residual 2 11=zero6:=by decide +kernel
theorem cell_2_12:residual 2 12=zero6:=by decide +kernel
theorem cell_2_13:residual 2 13=zero6:=by decide +kernel
theorem cell_2_14:residual 2 14=zero6:=by decide +kernel
theorem cell_2_15:residual 2 15=zero6:=by decide +kernel
theorem cell_2_16:residual 2 16=zero6:=by decide +kernel
theorem cell_2_17:residual 2 17=zero6:=by decide +kernel
theorem cell_2_18:residual 2 18=zero6:=by decide +kernel
theorem cell_2_19:residual 2 19=zero6:=by decide +kernel
theorem cell_2_20:residual 2 20=zero6:=by decide +kernel
theorem cell_2_21:residual 2 21=zero6:=by decide +kernel
theorem cell_2_22:residual 2 22=zero6:=by decide +kernel
theorem cell_2_23:residual 2 23=zero6:=by decide +kernel
theorem row2 (k:Nat)(hk:k<24):residual 2 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_2_0
  · rw [h]; exact cell_2_1
  · rw [h]; exact cell_2_2
  · rw [h]; exact cell_2_3
  · rw [h]; exact cell_2_4
  · rw [h]; exact cell_2_5
  · rw [h]; exact cell_2_6
  · rw [h]; exact cell_2_7
  · rw [h]; exact cell_2_8
  · rw [h]; exact cell_2_9
  · rw [h]; exact cell_2_10
  · rw [h]; exact cell_2_11
  · rw [h]; exact cell_2_12
  · rw [h]; exact cell_2_13
  · rw [h]; exact cell_2_14
  · rw [h]; exact cell_2_15
  · rw [h]; exact cell_2_16
  · rw [h]; exact cell_2_17
  · rw [h]; exact cell_2_18
  · rw [h]; exact cell_2_19
  · rw [h]; exact cell_2_20
  · rw [h]; exact cell_2_21
  · rw [h]; exact cell_2_22
  · rw [h]; exact cell_2_23
#print axioms row2
end D6Direct522Checks
