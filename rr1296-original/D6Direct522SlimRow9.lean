import D6Direct522Slim
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore D6Direct522Slim
set_option maxRecDepth 30000
theorem cell_9_0:residual 9 0=zero6:=by rw [residual_slim_eq 9 0 r9 c0 r9_exact c0_exact]; decide +kernel
theorem cell_9_1:residual 9 1=zero6:=by rw [residual_slim_eq 9 1 r9 c1 r9_exact c1_exact]; decide +kernel
theorem cell_9_2:residual 9 2=zero6:=by rw [residual_slim_eq 9 2 r9 c2 r9_exact c2_exact]; decide +kernel
theorem cell_9_3:residual 9 3=zero6:=by rw [residual_slim_eq 9 3 r9 c3 r9_exact c3_exact]; decide +kernel
theorem cell_9_4:residual 9 4=zero6:=by rw [residual_slim_eq 9 4 r9 c4 r9_exact c4_exact]; decide +kernel
theorem cell_9_5:residual 9 5=zero6:=by rw [residual_slim_eq 9 5 r9 c5 r9_exact c5_exact]; decide +kernel
theorem cell_9_6:residual 9 6=zero6:=by rw [residual_slim_eq 9 6 r9 c6 r9_exact c6_exact]; decide +kernel
theorem cell_9_7:residual 9 7=zero6:=by rw [residual_slim_eq 9 7 r9 c7 r9_exact c7_exact]; decide +kernel
theorem cell_9_8:residual 9 8=zero6:=by rw [residual_slim_eq 9 8 r9 c8 r9_exact c8_exact]; decide +kernel
theorem cell_9_9:residual 9 9=zero6:=by rw [residual_slim_eq 9 9 r9 c9 r9_exact c9_exact]; decide +kernel
theorem cell_9_10:residual 9 10=zero6:=by rw [residual_slim_eq 9 10 r9 c10 r9_exact c10_exact]; decide +kernel
theorem cell_9_11:residual 9 11=zero6:=by rw [residual_slim_eq 9 11 r9 c11 r9_exact c11_exact]; decide +kernel
theorem cell_9_12:residual 9 12=zero6:=by rw [residual_slim_eq 9 12 r9 c12 r9_exact c12_exact]; decide +kernel
theorem cell_9_13:residual 9 13=zero6:=by rw [residual_slim_eq 9 13 r9 c13 r9_exact c13_exact]; decide +kernel
theorem cell_9_14:residual 9 14=zero6:=by rw [residual_slim_eq 9 14 r9 c14 r9_exact c14_exact]; decide +kernel
theorem cell_9_15:residual 9 15=zero6:=by rw [residual_slim_eq 9 15 r9 c15 r9_exact c15_exact]; decide +kernel
theorem cell_9_16:residual 9 16=zero6:=by rw [residual_slim_eq 9 16 r9 c16 r9_exact c16_exact]; decide +kernel
theorem cell_9_17:residual 9 17=zero6:=by rw [residual_slim_eq 9 17 r9 c17 r9_exact c17_exact]; decide +kernel
theorem cell_9_18:residual 9 18=zero6:=by rw [residual_slim_eq 9 18 r9 c18 r9_exact c18_exact]; decide +kernel
theorem cell_9_19:residual 9 19=zero6:=by rw [residual_slim_eq 9 19 r9 c19 r9_exact c19_exact]; decide +kernel
theorem cell_9_20:residual 9 20=zero6:=by rw [residual_slim_eq 9 20 r9 c20 r9_exact c20_exact]; decide +kernel
theorem cell_9_21:residual 9 21=zero6:=by rw [residual_slim_eq 9 21 r9 c21 r9_exact c21_exact]; decide +kernel
theorem cell_9_22:residual 9 22=zero6:=by rw [residual_slim_eq 9 22 r9 c22 r9_exact c22_exact]; decide +kernel
theorem cell_9_23:residual 9 23=zero6:=by rw [residual_slim_eq 9 23 r9 c23 r9_exact c23_exact]; decide +kernel
theorem row9 (k:Nat)(hk:k<24):residual 9 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_9_0
  · rw [h]; exact cell_9_1
  · rw [h]; exact cell_9_2
  · rw [h]; exact cell_9_3
  · rw [h]; exact cell_9_4
  · rw [h]; exact cell_9_5
  · rw [h]; exact cell_9_6
  · rw [h]; exact cell_9_7
  · rw [h]; exact cell_9_8
  · rw [h]; exact cell_9_9
  · rw [h]; exact cell_9_10
  · rw [h]; exact cell_9_11
  · rw [h]; exact cell_9_12
  · rw [h]; exact cell_9_13
  · rw [h]; exact cell_9_14
  · rw [h]; exact cell_9_15
  · rw [h]; exact cell_9_16
  · rw [h]; exact cell_9_17
  · rw [h]; exact cell_9_18
  · rw [h]; exact cell_9_19
  · rw [h]; exact cell_9_20
  · rw [h]; exact cell_9_21
  · rw [h]; exact cell_9_22
  · rw [h]; exact cell_9_23
#print axioms row9
end D6Direct522Checks
