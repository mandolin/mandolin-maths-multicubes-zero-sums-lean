import D6Direct522Data
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
theorem cell_0_0:residual 0 0=zero6:=by decide +kernel
theorem cell_0_1:residual 0 1=zero6:=by decide +kernel
theorem cell_0_2:residual 0 2=zero6:=by decide +kernel
theorem cell_0_3:residual 0 3=zero6:=by decide +kernel
theorem cell_0_4:residual 0 4=zero6:=by decide +kernel
theorem cell_0_5:residual 0 5=zero6:=by decide +kernel
theorem cell_0_6:residual 0 6=zero6:=by decide +kernel
theorem cell_0_7:residual 0 7=zero6:=by decide +kernel
theorem cell_0_8:residual 0 8=zero6:=by decide +kernel
theorem cell_0_9:residual 0 9=zero6:=by decide +kernel
theorem cell_0_10:residual 0 10=zero6:=by decide +kernel
theorem cell_0_11:residual 0 11=zero6:=by decide +kernel
theorem cell_0_12:residual 0 12=zero6:=by decide +kernel
theorem cell_0_13:residual 0 13=zero6:=by decide +kernel
theorem cell_0_14:residual 0 14=zero6:=by decide +kernel
theorem cell_0_15:residual 0 15=zero6:=by decide +kernel
theorem cell_0_16:residual 0 16=zero6:=by decide +kernel
theorem cell_0_17:residual 0 17=zero6:=by decide +kernel
theorem cell_0_18:residual 0 18=zero6:=by decide +kernel
theorem cell_0_19:residual 0 19=zero6:=by decide +kernel
theorem cell_0_20:residual 0 20=zero6:=by decide +kernel
theorem cell_0_21:residual 0 21=zero6:=by decide +kernel
theorem cell_0_22:residual 0 22=zero6:=by decide +kernel
theorem cell_0_23:residual 0 23=zero6:=by decide +kernel
theorem row0 (k:Nat)(hk:k<24):residual 0 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_0_0
  · rw [h]; exact cell_0_1
  · rw [h]; exact cell_0_2
  · rw [h]; exact cell_0_3
  · rw [h]; exact cell_0_4
  · rw [h]; exact cell_0_5
  · rw [h]; exact cell_0_6
  · rw [h]; exact cell_0_7
  · rw [h]; exact cell_0_8
  · rw [h]; exact cell_0_9
  · rw [h]; exact cell_0_10
  · rw [h]; exact cell_0_11
  · rw [h]; exact cell_0_12
  · rw [h]; exact cell_0_13
  · rw [h]; exact cell_0_14
  · rw [h]; exact cell_0_15
  · rw [h]; exact cell_0_16
  · rw [h]; exact cell_0_17
  · rw [h]; exact cell_0_18
  · rw [h]; exact cell_0_19
  · rw [h]; exact cell_0_20
  · rw [h]; exact cell_0_21
  · rw [h]; exact cell_0_22
  · rw [h]; exact cell_0_23
#print axioms row0
end D6Direct522Checks
