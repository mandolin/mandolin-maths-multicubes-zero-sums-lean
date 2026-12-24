import D6Direct522Slim
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore D6Direct522Slim
set_option maxRecDepth 30000
theorem cell_11_0:residual 11 0=zero6:=by rw [residual_slim_eq 11 0 r11 c0 r11_exact c0_exact]; decide +kernel
theorem cell_11_1:residual 11 1=zero6:=by rw [residual_slim_eq 11 1 r11 c1 r11_exact c1_exact]; decide +kernel
theorem cell_11_2:residual 11 2=zero6:=by rw [residual_slim_eq 11 2 r11 c2 r11_exact c2_exact]; decide +kernel
theorem cell_11_3:residual 11 3=zero6:=by rw [residual_slim_eq 11 3 r11 c3 r11_exact c3_exact]; decide +kernel
theorem cell_11_4:residual 11 4=zero6:=by rw [residual_slim_eq 11 4 r11 c4 r11_exact c4_exact]; decide +kernel
theorem cell_11_5:residual 11 5=zero6:=by rw [residual_slim_eq 11 5 r11 c5 r11_exact c5_exact]; decide +kernel
theorem cell_11_6:residual 11 6=zero6:=by rw [residual_slim_eq 11 6 r11 c6 r11_exact c6_exact]; decide +kernel
theorem cell_11_7:residual 11 7=zero6:=by rw [residual_slim_eq 11 7 r11 c7 r11_exact c7_exact]; decide +kernel
theorem cell_11_8:residual 11 8=zero6:=by rw [residual_slim_eq 11 8 r11 c8 r11_exact c8_exact]; decide +kernel
theorem cell_11_9:residual 11 9=zero6:=by rw [residual_slim_eq 11 9 r11 c9 r11_exact c9_exact]; decide +kernel
theorem cell_11_10:residual 11 10=zero6:=by rw [residual_slim_eq 11 10 r11 c10 r11_exact c10_exact]; decide +kernel
theorem cell_11_11:residual 11 11=zero6:=by rw [residual_slim_eq 11 11 r11 c11 r11_exact c11_exact]; decide +kernel
theorem cell_11_12:residual 11 12=zero6:=by rw [residual_slim_eq 11 12 r11 c12 r11_exact c12_exact]; decide +kernel
theorem cell_11_13:residual 11 13=zero6:=by rw [residual_slim_eq 11 13 r11 c13 r11_exact c13_exact]; decide +kernel
theorem cell_11_14:residual 11 14=zero6:=by rw [residual_slim_eq 11 14 r11 c14 r11_exact c14_exact]; decide +kernel
theorem cell_11_15:residual 11 15=zero6:=by rw [residual_slim_eq 11 15 r11 c15 r11_exact c15_exact]; decide +kernel
theorem cell_11_16:residual 11 16=zero6:=by rw [residual_slim_eq 11 16 r11 c16 r11_exact c16_exact]; decide +kernel
theorem cell_11_17:residual 11 17=zero6:=by rw [residual_slim_eq 11 17 r11 c17 r11_exact c17_exact]; decide +kernel
theorem cell_11_18:residual 11 18=zero6:=by rw [residual_slim_eq 11 18 r11 c18 r11_exact c18_exact]; decide +kernel
theorem cell_11_19:residual 11 19=zero6:=by rw [residual_slim_eq 11 19 r11 c19 r11_exact c19_exact]; decide +kernel
theorem cell_11_20:residual 11 20=zero6:=by rw [residual_slim_eq 11 20 r11 c20 r11_exact c20_exact]; decide +kernel
theorem cell_11_21:residual 11 21=zero6:=by rw [residual_slim_eq 11 21 r11 c21 r11_exact c21_exact]; decide +kernel
theorem cell_11_22:residual 11 22=zero6:=by rw [residual_slim_eq 11 22 r11 c22 r11_exact c22_exact]; decide +kernel
theorem cell_11_23:residual 11 23=zero6:=by rw [residual_slim_eq 11 23 r11 c23 r11_exact c23_exact]; decide +kernel
theorem row11 (k:Nat)(hk:k<24):residual 11 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_11_0
  · rw [h]; exact cell_11_1
  · rw [h]; exact cell_11_2
  · rw [h]; exact cell_11_3
  · rw [h]; exact cell_11_4
  · rw [h]; exact cell_11_5
  · rw [h]; exact cell_11_6
  · rw [h]; exact cell_11_7
  · rw [h]; exact cell_11_8
  · rw [h]; exact cell_11_9
  · rw [h]; exact cell_11_10
  · rw [h]; exact cell_11_11
  · rw [h]; exact cell_11_12
  · rw [h]; exact cell_11_13
  · rw [h]; exact cell_11_14
  · rw [h]; exact cell_11_15
  · rw [h]; exact cell_11_16
  · rw [h]; exact cell_11_17
  · rw [h]; exact cell_11_18
  · rw [h]; exact cell_11_19
  · rw [h]; exact cell_11_20
  · rw [h]; exact cell_11_21
  · rw [h]; exact cell_11_22
  · rw [h]; exact cell_11_23
#print axioms row11
end D6Direct522Checks
