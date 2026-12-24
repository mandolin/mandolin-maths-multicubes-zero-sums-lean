import D6Direct522Slim
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore D6Direct522Slim
set_option maxRecDepth 30000
theorem cell_16_0:residual 16 0=zero6:=by rw [residual_slim_eq 16 0 r16 c0 r16_exact c0_exact]; decide +kernel
theorem cell_16_1:residual 16 1=zero6:=by rw [residual_slim_eq 16 1 r16 c1 r16_exact c1_exact]; decide +kernel
theorem cell_16_2:residual 16 2=zero6:=by rw [residual_slim_eq 16 2 r16 c2 r16_exact c2_exact]; decide +kernel
theorem cell_16_3:residual 16 3=zero6:=by rw [residual_slim_eq 16 3 r16 c3 r16_exact c3_exact]; decide +kernel
theorem cell_16_4:residual 16 4=zero6:=by rw [residual_slim_eq 16 4 r16 c4 r16_exact c4_exact]; decide +kernel
theorem cell_16_5:residual 16 5=zero6:=by rw [residual_slim_eq 16 5 r16 c5 r16_exact c5_exact]; decide +kernel
theorem cell_16_6:residual 16 6=zero6:=by rw [residual_slim_eq 16 6 r16 c6 r16_exact c6_exact]; decide +kernel
theorem cell_16_7:residual 16 7=zero6:=by rw [residual_slim_eq 16 7 r16 c7 r16_exact c7_exact]; decide +kernel
theorem cell_16_8:residual 16 8=zero6:=by rw [residual_slim_eq 16 8 r16 c8 r16_exact c8_exact]; decide +kernel
theorem cell_16_9:residual 16 9=zero6:=by rw [residual_slim_eq 16 9 r16 c9 r16_exact c9_exact]; decide +kernel
theorem cell_16_10:residual 16 10=zero6:=by rw [residual_slim_eq 16 10 r16 c10 r16_exact c10_exact]; decide +kernel
theorem cell_16_11:residual 16 11=zero6:=by rw [residual_slim_eq 16 11 r16 c11 r16_exact c11_exact]; decide +kernel
theorem cell_16_12:residual 16 12=zero6:=by rw [residual_slim_eq 16 12 r16 c12 r16_exact c12_exact]; decide +kernel
theorem cell_16_13:residual 16 13=zero6:=by rw [residual_slim_eq 16 13 r16 c13 r16_exact c13_exact]; decide +kernel
theorem cell_16_14:residual 16 14=zero6:=by rw [residual_slim_eq 16 14 r16 c14 r16_exact c14_exact]; decide +kernel
theorem cell_16_15:residual 16 15=zero6:=by rw [residual_slim_eq 16 15 r16 c15 r16_exact c15_exact]; decide +kernel
theorem cell_16_16:residual 16 16=zero6:=by rw [residual_slim_eq 16 16 r16 c16 r16_exact c16_exact]; decide +kernel
theorem cell_16_17:residual 16 17=zero6:=by rw [residual_slim_eq 16 17 r16 c17 r16_exact c17_exact]; decide +kernel
theorem cell_16_18:residual 16 18=zero6:=by rw [residual_slim_eq 16 18 r16 c18 r16_exact c18_exact]; decide +kernel
theorem cell_16_19:residual 16 19=zero6:=by rw [residual_slim_eq 16 19 r16 c19 r16_exact c19_exact]; decide +kernel
theorem cell_16_20:residual 16 20=zero6:=by rw [residual_slim_eq 16 20 r16 c20 r16_exact c20_exact]; decide +kernel
theorem cell_16_21:residual 16 21=zero6:=by rw [residual_slim_eq 16 21 r16 c21 r16_exact c21_exact]; decide +kernel
theorem cell_16_22:residual 16 22=zero6:=by rw [residual_slim_eq 16 22 r16 c22 r16_exact c22_exact]; decide +kernel
theorem cell_16_23:residual 16 23=zero6:=by rw [residual_slim_eq 16 23 r16 c23 r16_exact c23_exact]; decide +kernel
theorem row16 (k:Nat)(hk:k<24):residual 16 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_16_0
  · rw [h]; exact cell_16_1
  · rw [h]; exact cell_16_2
  · rw [h]; exact cell_16_3
  · rw [h]; exact cell_16_4
  · rw [h]; exact cell_16_5
  · rw [h]; exact cell_16_6
  · rw [h]; exact cell_16_7
  · rw [h]; exact cell_16_8
  · rw [h]; exact cell_16_9
  · rw [h]; exact cell_16_10
  · rw [h]; exact cell_16_11
  · rw [h]; exact cell_16_12
  · rw [h]; exact cell_16_13
  · rw [h]; exact cell_16_14
  · rw [h]; exact cell_16_15
  · rw [h]; exact cell_16_16
  · rw [h]; exact cell_16_17
  · rw [h]; exact cell_16_18
  · rw [h]; exact cell_16_19
  · rw [h]; exact cell_16_20
  · rw [h]; exact cell_16_21
  · rw [h]; exact cell_16_22
  · rw [h]; exact cell_16_23
#print axioms row16
end D6Direct522Checks
