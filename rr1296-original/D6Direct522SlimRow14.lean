import D6Direct522Slim
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore D6Direct522Slim
set_option maxRecDepth 30000
theorem cell_14_0:residual 14 0=zero6:=by rw [residual_slim_eq 14 0 r14 c0 r14_exact c0_exact]; decide +kernel
theorem cell_14_1:residual 14 1=zero6:=by rw [residual_slim_eq 14 1 r14 c1 r14_exact c1_exact]; decide +kernel
theorem cell_14_2:residual 14 2=zero6:=by rw [residual_slim_eq 14 2 r14 c2 r14_exact c2_exact]; decide +kernel
theorem cell_14_3:residual 14 3=zero6:=by rw [residual_slim_eq 14 3 r14 c3 r14_exact c3_exact]; decide +kernel
theorem cell_14_4:residual 14 4=zero6:=by rw [residual_slim_eq 14 4 r14 c4 r14_exact c4_exact]; decide +kernel
theorem cell_14_5:residual 14 5=zero6:=by rw [residual_slim_eq 14 5 r14 c5 r14_exact c5_exact]; decide +kernel
theorem cell_14_6:residual 14 6=zero6:=by rw [residual_slim_eq 14 6 r14 c6 r14_exact c6_exact]; decide +kernel
theorem cell_14_7:residual 14 7=zero6:=by rw [residual_slim_eq 14 7 r14 c7 r14_exact c7_exact]; decide +kernel
theorem cell_14_8:residual 14 8=zero6:=by rw [residual_slim_eq 14 8 r14 c8 r14_exact c8_exact]; decide +kernel
theorem cell_14_9:residual 14 9=zero6:=by rw [residual_slim_eq 14 9 r14 c9 r14_exact c9_exact]; decide +kernel
theorem cell_14_10:residual 14 10=zero6:=by rw [residual_slim_eq 14 10 r14 c10 r14_exact c10_exact]; decide +kernel
theorem cell_14_11:residual 14 11=zero6:=by rw [residual_slim_eq 14 11 r14 c11 r14_exact c11_exact]; decide +kernel
theorem cell_14_12:residual 14 12=zero6:=by rw [residual_slim_eq 14 12 r14 c12 r14_exact c12_exact]; decide +kernel
theorem cell_14_13:residual 14 13=zero6:=by rw [residual_slim_eq 14 13 r14 c13 r14_exact c13_exact]; decide +kernel
theorem cell_14_14:residual 14 14=zero6:=by rw [residual_slim_eq 14 14 r14 c14 r14_exact c14_exact]; decide +kernel
theorem cell_14_15:residual 14 15=zero6:=by rw [residual_slim_eq 14 15 r14 c15 r14_exact c15_exact]; decide +kernel
theorem cell_14_16:residual 14 16=zero6:=by rw [residual_slim_eq 14 16 r14 c16 r14_exact c16_exact]; decide +kernel
theorem cell_14_17:residual 14 17=zero6:=by rw [residual_slim_eq 14 17 r14 c17 r14_exact c17_exact]; decide +kernel
theorem cell_14_18:residual 14 18=zero6:=by rw [residual_slim_eq 14 18 r14 c18 r14_exact c18_exact]; decide +kernel
theorem cell_14_19:residual 14 19=zero6:=by rw [residual_slim_eq 14 19 r14 c19 r14_exact c19_exact]; decide +kernel
theorem cell_14_20:residual 14 20=zero6:=by rw [residual_slim_eq 14 20 r14 c20 r14_exact c20_exact]; decide +kernel
theorem cell_14_21:residual 14 21=zero6:=by rw [residual_slim_eq 14 21 r14 c21 r14_exact c21_exact]; decide +kernel
theorem cell_14_22:residual 14 22=zero6:=by rw [residual_slim_eq 14 22 r14 c22 r14_exact c22_exact]; decide +kernel
theorem cell_14_23:residual 14 23=zero6:=by rw [residual_slim_eq 14 23 r14 c23 r14_exact c23_exact]; decide +kernel
theorem row14 (k:Nat)(hk:k<24):residual 14 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_14_0
  · rw [h]; exact cell_14_1
  · rw [h]; exact cell_14_2
  · rw [h]; exact cell_14_3
  · rw [h]; exact cell_14_4
  · rw [h]; exact cell_14_5
  · rw [h]; exact cell_14_6
  · rw [h]; exact cell_14_7
  · rw [h]; exact cell_14_8
  · rw [h]; exact cell_14_9
  · rw [h]; exact cell_14_10
  · rw [h]; exact cell_14_11
  · rw [h]; exact cell_14_12
  · rw [h]; exact cell_14_13
  · rw [h]; exact cell_14_14
  · rw [h]; exact cell_14_15
  · rw [h]; exact cell_14_16
  · rw [h]; exact cell_14_17
  · rw [h]; exact cell_14_18
  · rw [h]; exact cell_14_19
  · rw [h]; exact cell_14_20
  · rw [h]; exact cell_14_21
  · rw [h]; exact cell_14_22
  · rw [h]; exact cell_14_23
#print axioms row14
end D6Direct522Checks
