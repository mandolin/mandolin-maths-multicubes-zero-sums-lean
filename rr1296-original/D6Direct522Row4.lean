import D6Direct522Data
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
theorem cell_4_0:residual 4 0=zero6:=by decide +kernel
theorem cell_4_1:residual 4 1=zero6:=by decide +kernel
theorem cell_4_2:residual 4 2=zero6:=by decide +kernel
theorem cell_4_3:residual 4 3=zero6:=by decide +kernel
theorem cell_4_4:residual 4 4=zero6:=by decide +kernel
theorem cell_4_5:residual 4 5=zero6:=by decide +kernel
theorem cell_4_6:residual 4 6=zero6:=by decide +kernel
theorem cell_4_7:residual 4 7=zero6:=by decide +kernel
theorem cell_4_8:residual 4 8=zero6:=by decide +kernel
theorem cell_4_9:residual 4 9=zero6:=by decide +kernel
theorem cell_4_10:residual 4 10=zero6:=by decide +kernel
theorem cell_4_11:residual 4 11=zero6:=by decide +kernel
theorem cell_4_12:residual 4 12=zero6:=by decide +kernel
theorem cell_4_13:residual 4 13=zero6:=by decide +kernel
theorem cell_4_14:residual 4 14=zero6:=by decide +kernel
theorem cell_4_15:residual 4 15=zero6:=by decide +kernel
theorem cell_4_16:residual 4 16=zero6:=by decide +kernel
theorem cell_4_17:residual 4 17=zero6:=by decide +kernel
theorem cell_4_18:residual 4 18=zero6:=by decide +kernel
theorem cell_4_19:residual 4 19=zero6:=by decide +kernel
theorem cell_4_20:residual 4 20=zero6:=by decide +kernel
theorem cell_4_21:residual 4 21=zero6:=by decide +kernel
theorem cell_4_22:residual 4 22=zero6:=by decide +kernel
theorem cell_4_23:residual 4 23=zero6:=by decide +kernel
theorem row4 (k:Nat)(hk:k<24):residual 4 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_4_0
  · rw [h]; exact cell_4_1
  · rw [h]; exact cell_4_2
  · rw [h]; exact cell_4_3
  · rw [h]; exact cell_4_4
  · rw [h]; exact cell_4_5
  · rw [h]; exact cell_4_6
  · rw [h]; exact cell_4_7
  · rw [h]; exact cell_4_8
  · rw [h]; exact cell_4_9
  · rw [h]; exact cell_4_10
  · rw [h]; exact cell_4_11
  · rw [h]; exact cell_4_12
  · rw [h]; exact cell_4_13
  · rw [h]; exact cell_4_14
  · rw [h]; exact cell_4_15
  · rw [h]; exact cell_4_16
  · rw [h]; exact cell_4_17
  · rw [h]; exact cell_4_18
  · rw [h]; exact cell_4_19
  · rw [h]; exact cell_4_20
  · rw [h]; exact cell_4_21
  · rw [h]; exact cell_4_22
  · rw [h]; exact cell_4_23
#print axioms row4
end D6Direct522Checks
