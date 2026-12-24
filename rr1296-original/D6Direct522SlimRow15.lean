import D6Direct522Slim
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore D6Direct522Slim
set_option maxRecDepth 30000
theorem cell_15_0:residual 15 0=zero6:=by rw [residual_slim_eq 15 0 r15 c0 r15_exact c0_exact]; decide +kernel
theorem cell_15_1:residual 15 1=zero6:=by rw [residual_slim_eq 15 1 r15 c1 r15_exact c1_exact]; decide +kernel
theorem cell_15_2:residual 15 2=zero6:=by rw [residual_slim_eq 15 2 r15 c2 r15_exact c2_exact]; decide +kernel
theorem cell_15_3:residual 15 3=zero6:=by rw [residual_slim_eq 15 3 r15 c3 r15_exact c3_exact]; decide +kernel
theorem cell_15_4:residual 15 4=zero6:=by rw [residual_slim_eq 15 4 r15 c4 r15_exact c4_exact]; decide +kernel
theorem cell_15_5:residual 15 5=zero6:=by rw [residual_slim_eq 15 5 r15 c5 r15_exact c5_exact]; decide +kernel
theorem cell_15_6:residual 15 6=zero6:=by rw [residual_slim_eq 15 6 r15 c6 r15_exact c6_exact]; decide +kernel
theorem cell_15_7:residual 15 7=zero6:=by rw [residual_slim_eq 15 7 r15 c7 r15_exact c7_exact]; decide +kernel
theorem cell_15_8:residual 15 8=zero6:=by rw [residual_slim_eq 15 8 r15 c8 r15_exact c8_exact]; decide +kernel
theorem cell_15_9:residual 15 9=zero6:=by rw [residual_slim_eq 15 9 r15 c9 r15_exact c9_exact]; decide +kernel
theorem cell_15_10:residual 15 10=zero6:=by rw [residual_slim_eq 15 10 r15 c10 r15_exact c10_exact]; decide +kernel
theorem cell_15_11:residual 15 11=zero6:=by rw [residual_slim_eq 15 11 r15 c11 r15_exact c11_exact]; decide +kernel
theorem cell_15_12:residual 15 12=zero6:=by rw [residual_slim_eq 15 12 r15 c12 r15_exact c12_exact]; decide +kernel
theorem cell_15_13:residual 15 13=zero6:=by rw [residual_slim_eq 15 13 r15 c13 r15_exact c13_exact]; decide +kernel
theorem cell_15_14:residual 15 14=zero6:=by rw [residual_slim_eq 15 14 r15 c14 r15_exact c14_exact]; decide +kernel
theorem cell_15_15:residual 15 15=zero6:=by rw [residual_slim_eq 15 15 r15 c15 r15_exact c15_exact]; decide +kernel
theorem cell_15_16:residual 15 16=zero6:=by rw [residual_slim_eq 15 16 r15 c16 r15_exact c16_exact]; decide +kernel
theorem cell_15_17:residual 15 17=zero6:=by rw [residual_slim_eq 15 17 r15 c17 r15_exact c17_exact]; decide +kernel
theorem cell_15_18:residual 15 18=zero6:=by rw [residual_slim_eq 15 18 r15 c18 r15_exact c18_exact]; decide +kernel
theorem cell_15_19:residual 15 19=zero6:=by rw [residual_slim_eq 15 19 r15 c19 r15_exact c19_exact]; decide +kernel
theorem cell_15_20:residual 15 20=zero6:=by rw [residual_slim_eq 15 20 r15 c20 r15_exact c20_exact]; decide +kernel
theorem cell_15_21:residual 15 21=zero6:=by rw [residual_slim_eq 15 21 r15 c21 r15_exact c21_exact]; decide +kernel
theorem cell_15_22:residual 15 22=zero6:=by rw [residual_slim_eq 15 22 r15 c22 r15_exact c22_exact]; decide +kernel
theorem cell_15_23:residual 15 23=zero6:=by rw [residual_slim_eq 15 23 r15 c23 r15_exact c23_exact]; decide +kernel
theorem row15 (k:Nat)(hk:k<24):residual 15 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_15_0
  · rw [h]; exact cell_15_1
  · rw [h]; exact cell_15_2
  · rw [h]; exact cell_15_3
  · rw [h]; exact cell_15_4
  · rw [h]; exact cell_15_5
  · rw [h]; exact cell_15_6
  · rw [h]; exact cell_15_7
  · rw [h]; exact cell_15_8
  · rw [h]; exact cell_15_9
  · rw [h]; exact cell_15_10
  · rw [h]; exact cell_15_11
  · rw [h]; exact cell_15_12
  · rw [h]; exact cell_15_13
  · rw [h]; exact cell_15_14
  · rw [h]; exact cell_15_15
  · rw [h]; exact cell_15_16
  · rw [h]; exact cell_15_17
  · rw [h]; exact cell_15_18
  · rw [h]; exact cell_15_19
  · rw [h]; exact cell_15_20
  · rw [h]; exact cell_15_21
  · rw [h]; exact cell_15_22
  · rw [h]; exact cell_15_23
#print axioms row15
end D6Direct522Checks
