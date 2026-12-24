import D6Direct522Slim
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore D6Direct522Slim
set_option maxRecDepth 30000
theorem cell_12_0:residual 12 0=zero6:=by rw [residual_slim_eq 12 0 r12 c0 r12_exact c0_exact]; decide +kernel
theorem cell_12_1:residual 12 1=zero6:=by rw [residual_slim_eq 12 1 r12 c1 r12_exact c1_exact]; decide +kernel
theorem cell_12_2:residual 12 2=zero6:=by rw [residual_slim_eq 12 2 r12 c2 r12_exact c2_exact]; decide +kernel
theorem cell_12_3:residual 12 3=zero6:=by rw [residual_slim_eq 12 3 r12 c3 r12_exact c3_exact]; decide +kernel
theorem cell_12_4:residual 12 4=zero6:=by rw [residual_slim_eq 12 4 r12 c4 r12_exact c4_exact]; decide +kernel
theorem cell_12_5:residual 12 5=zero6:=by rw [residual_slim_eq 12 5 r12 c5 r12_exact c5_exact]; decide +kernel
theorem cell_12_6:residual 12 6=zero6:=by rw [residual_slim_eq 12 6 r12 c6 r12_exact c6_exact]; decide +kernel
theorem cell_12_7:residual 12 7=zero6:=by rw [residual_slim_eq 12 7 r12 c7 r12_exact c7_exact]; decide +kernel
theorem cell_12_8:residual 12 8=zero6:=by rw [residual_slim_eq 12 8 r12 c8 r12_exact c8_exact]; decide +kernel
theorem cell_12_9:residual 12 9=zero6:=by rw [residual_slim_eq 12 9 r12 c9 r12_exact c9_exact]; decide +kernel
theorem cell_12_10:residual 12 10=zero6:=by rw [residual_slim_eq 12 10 r12 c10 r12_exact c10_exact]; decide +kernel
theorem cell_12_11:residual 12 11=zero6:=by rw [residual_slim_eq 12 11 r12 c11 r12_exact c11_exact]; decide +kernel
theorem cell_12_12:residual 12 12=zero6:=by rw [residual_slim_eq 12 12 r12 c12 r12_exact c12_exact]; decide +kernel
theorem cell_12_13:residual 12 13=zero6:=by rw [residual_slim_eq 12 13 r12 c13 r12_exact c13_exact]; decide +kernel
theorem cell_12_14:residual 12 14=zero6:=by rw [residual_slim_eq 12 14 r12 c14 r12_exact c14_exact]; decide +kernel
theorem cell_12_15:residual 12 15=zero6:=by rw [residual_slim_eq 12 15 r12 c15 r12_exact c15_exact]; decide +kernel
theorem cell_12_16:residual 12 16=zero6:=by rw [residual_slim_eq 12 16 r12 c16 r12_exact c16_exact]; decide +kernel
theorem cell_12_17:residual 12 17=zero6:=by rw [residual_slim_eq 12 17 r12 c17 r12_exact c17_exact]; decide +kernel
theorem cell_12_18:residual 12 18=zero6:=by rw [residual_slim_eq 12 18 r12 c18 r12_exact c18_exact]; decide +kernel
theorem cell_12_19:residual 12 19=zero6:=by rw [residual_slim_eq 12 19 r12 c19 r12_exact c19_exact]; decide +kernel
theorem cell_12_20:residual 12 20=zero6:=by rw [residual_slim_eq 12 20 r12 c20 r12_exact c20_exact]; decide +kernel
theorem cell_12_21:residual 12 21=zero6:=by rw [residual_slim_eq 12 21 r12 c21 r12_exact c21_exact]; decide +kernel
theorem cell_12_22:residual 12 22=zero6:=by rw [residual_slim_eq 12 22 r12 c22 r12_exact c22_exact]; decide +kernel
theorem cell_12_23:residual 12 23=zero6:=by rw [residual_slim_eq 12 23 r12 c23 r12_exact c23_exact]; decide +kernel
theorem row12 (k:Nat)(hk:k<24):residual 12 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_12_0
  · rw [h]; exact cell_12_1
  · rw [h]; exact cell_12_2
  · rw [h]; exact cell_12_3
  · rw [h]; exact cell_12_4
  · rw [h]; exact cell_12_5
  · rw [h]; exact cell_12_6
  · rw [h]; exact cell_12_7
  · rw [h]; exact cell_12_8
  · rw [h]; exact cell_12_9
  · rw [h]; exact cell_12_10
  · rw [h]; exact cell_12_11
  · rw [h]; exact cell_12_12
  · rw [h]; exact cell_12_13
  · rw [h]; exact cell_12_14
  · rw [h]; exact cell_12_15
  · rw [h]; exact cell_12_16
  · rw [h]; exact cell_12_17
  · rw [h]; exact cell_12_18
  · rw [h]; exact cell_12_19
  · rw [h]; exact cell_12_20
  · rw [h]; exact cell_12_21
  · rw [h]; exact cell_12_22
  · rw [h]; exact cell_12_23
#print axioms row12
end D6Direct522Checks
