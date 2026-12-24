import D6Direct522Slim
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore D6Direct522Slim
set_option maxRecDepth 30000
theorem cell_17_0:residual 17 0=zero6:=by rw [residual_slim_eq 17 0 r17 c0 r17_exact c0_exact]; decide +kernel
theorem cell_17_1:residual 17 1=zero6:=by rw [residual_slim_eq 17 1 r17 c1 r17_exact c1_exact]; decide +kernel
theorem cell_17_2:residual 17 2=zero6:=by rw [residual_slim_eq 17 2 r17 c2 r17_exact c2_exact]; decide +kernel
theorem cell_17_3:residual 17 3=zero6:=by rw [residual_slim_eq 17 3 r17 c3 r17_exact c3_exact]; decide +kernel
theorem cell_17_4:residual 17 4=zero6:=by rw [residual_slim_eq 17 4 r17 c4 r17_exact c4_exact]; decide +kernel
theorem cell_17_5:residual 17 5=zero6:=by rw [residual_slim_eq 17 5 r17 c5 r17_exact c5_exact]; decide +kernel
theorem cell_17_6:residual 17 6=zero6:=by rw [residual_slim_eq 17 6 r17 c6 r17_exact c6_exact]; decide +kernel
theorem cell_17_7:residual 17 7=zero6:=by rw [residual_slim_eq 17 7 r17 c7 r17_exact c7_exact]; decide +kernel
theorem cell_17_8:residual 17 8=zero6:=by rw [residual_slim_eq 17 8 r17 c8 r17_exact c8_exact]; decide +kernel
theorem cell_17_9:residual 17 9=zero6:=by rw [residual_slim_eq 17 9 r17 c9 r17_exact c9_exact]; decide +kernel
theorem cell_17_10:residual 17 10=zero6:=by rw [residual_slim_eq 17 10 r17 c10 r17_exact c10_exact]; decide +kernel
theorem cell_17_11:residual 17 11=zero6:=by rw [residual_slim_eq 17 11 r17 c11 r17_exact c11_exact]; decide +kernel
theorem cell_17_12:residual 17 12=zero6:=by rw [residual_slim_eq 17 12 r17 c12 r17_exact c12_exact]; decide +kernel
theorem cell_17_13:residual 17 13=zero6:=by rw [residual_slim_eq 17 13 r17 c13 r17_exact c13_exact]; decide +kernel
theorem cell_17_14:residual 17 14=zero6:=by rw [residual_slim_eq 17 14 r17 c14 r17_exact c14_exact]; decide +kernel
theorem cell_17_15:residual 17 15=zero6:=by rw [residual_slim_eq 17 15 r17 c15 r17_exact c15_exact]; decide +kernel
theorem cell_17_16:residual 17 16=zero6:=by rw [residual_slim_eq 17 16 r17 c16 r17_exact c16_exact]; decide +kernel
theorem cell_17_17:residual 17 17=zero6:=by rw [residual_slim_eq 17 17 r17 c17 r17_exact c17_exact]; decide +kernel
theorem cell_17_18:residual 17 18=zero6:=by rw [residual_slim_eq 17 18 r17 c18 r17_exact c18_exact]; decide +kernel
theorem cell_17_19:residual 17 19=zero6:=by rw [residual_slim_eq 17 19 r17 c19 r17_exact c19_exact]; decide +kernel
theorem cell_17_20:residual 17 20=zero6:=by rw [residual_slim_eq 17 20 r17 c20 r17_exact c20_exact]; decide +kernel
theorem cell_17_21:residual 17 21=zero6:=by rw [residual_slim_eq 17 21 r17 c21 r17_exact c21_exact]; decide +kernel
theorem cell_17_22:residual 17 22=zero6:=by rw [residual_slim_eq 17 22 r17 c22 r17_exact c22_exact]; decide +kernel
theorem cell_17_23:residual 17 23=zero6:=by rw [residual_slim_eq 17 23 r17 c23 r17_exact c23_exact]; decide +kernel
theorem row17 (k:Nat)(hk:k<24):residual 17 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_17_0
  · rw [h]; exact cell_17_1
  · rw [h]; exact cell_17_2
  · rw [h]; exact cell_17_3
  · rw [h]; exact cell_17_4
  · rw [h]; exact cell_17_5
  · rw [h]; exact cell_17_6
  · rw [h]; exact cell_17_7
  · rw [h]; exact cell_17_8
  · rw [h]; exact cell_17_9
  · rw [h]; exact cell_17_10
  · rw [h]; exact cell_17_11
  · rw [h]; exact cell_17_12
  · rw [h]; exact cell_17_13
  · rw [h]; exact cell_17_14
  · rw [h]; exact cell_17_15
  · rw [h]; exact cell_17_16
  · rw [h]; exact cell_17_17
  · rw [h]; exact cell_17_18
  · rw [h]; exact cell_17_19
  · rw [h]; exact cell_17_20
  · rw [h]; exact cell_17_21
  · rw [h]; exact cell_17_22
  · rw [h]; exact cell_17_23
#print axioms row17
end D6Direct522Checks
