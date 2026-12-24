import D6Direct522Slim
namespace D6Direct522Checks
open D6Direct522Data D6DirectWeightedBasisCore D6Direct522Slim
set_option maxRecDepth 30000
theorem cell_10_0:residual 10 0=zero6:=by rw [residual_slim_eq 10 0 r10 c0 r10_exact c0_exact]; decide +kernel
theorem cell_10_1:residual 10 1=zero6:=by rw [residual_slim_eq 10 1 r10 c1 r10_exact c1_exact]; decide +kernel
theorem cell_10_2:residual 10 2=zero6:=by rw [residual_slim_eq 10 2 r10 c2 r10_exact c2_exact]; decide +kernel
theorem cell_10_3:residual 10 3=zero6:=by rw [residual_slim_eq 10 3 r10 c3 r10_exact c3_exact]; decide +kernel
theorem cell_10_4:residual 10 4=zero6:=by rw [residual_slim_eq 10 4 r10 c4 r10_exact c4_exact]; decide +kernel
theorem cell_10_5:residual 10 5=zero6:=by rw [residual_slim_eq 10 5 r10 c5 r10_exact c5_exact]; decide +kernel
theorem cell_10_6:residual 10 6=zero6:=by rw [residual_slim_eq 10 6 r10 c6 r10_exact c6_exact]; decide +kernel
theorem cell_10_7:residual 10 7=zero6:=by rw [residual_slim_eq 10 7 r10 c7 r10_exact c7_exact]; decide +kernel
theorem cell_10_8:residual 10 8=zero6:=by rw [residual_slim_eq 10 8 r10 c8 r10_exact c8_exact]; decide +kernel
theorem cell_10_9:residual 10 9=zero6:=by rw [residual_slim_eq 10 9 r10 c9 r10_exact c9_exact]; decide +kernel
theorem cell_10_10:residual 10 10=zero6:=by rw [residual_slim_eq 10 10 r10 c10 r10_exact c10_exact]; decide +kernel
theorem cell_10_11:residual 10 11=zero6:=by rw [residual_slim_eq 10 11 r10 c11 r10_exact c11_exact]; decide +kernel
theorem cell_10_12:residual 10 12=zero6:=by rw [residual_slim_eq 10 12 r10 c12 r10_exact c12_exact]; decide +kernel
theorem cell_10_13:residual 10 13=zero6:=by rw [residual_slim_eq 10 13 r10 c13 r10_exact c13_exact]; decide +kernel
theorem cell_10_14:residual 10 14=zero6:=by rw [residual_slim_eq 10 14 r10 c14 r10_exact c14_exact]; decide +kernel
theorem cell_10_15:residual 10 15=zero6:=by rw [residual_slim_eq 10 15 r10 c15 r10_exact c15_exact]; decide +kernel
theorem cell_10_16:residual 10 16=zero6:=by rw [residual_slim_eq 10 16 r10 c16 r10_exact c16_exact]; decide +kernel
theorem cell_10_17:residual 10 17=zero6:=by rw [residual_slim_eq 10 17 r10 c17 r10_exact c17_exact]; decide +kernel
theorem cell_10_18:residual 10 18=zero6:=by rw [residual_slim_eq 10 18 r10 c18 r10_exact c18_exact]; decide +kernel
theorem cell_10_19:residual 10 19=zero6:=by rw [residual_slim_eq 10 19 r10 c19 r10_exact c19_exact]; decide +kernel
theorem cell_10_20:residual 10 20=zero6:=by rw [residual_slim_eq 10 20 r10 c20 r10_exact c20_exact]; decide +kernel
theorem cell_10_21:residual 10 21=zero6:=by rw [residual_slim_eq 10 21 r10 c21 r10_exact c21_exact]; decide +kernel
theorem cell_10_22:residual 10 22=zero6:=by rw [residual_slim_eq 10 22 r10 c22 r10_exact c22_exact]; decide +kernel
theorem cell_10_23:residual 10 23=zero6:=by rw [residual_slim_eq 10 23 r10 c23 r10_exact c23_exact]; decide +kernel
theorem row10 (k:Nat)(hk:k<24):residual 10 k=zero6:=by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact cell_10_0
  · rw [h]; exact cell_10_1
  · rw [h]; exact cell_10_2
  · rw [h]; exact cell_10_3
  · rw [h]; exact cell_10_4
  · rw [h]; exact cell_10_5
  · rw [h]; exact cell_10_6
  · rw [h]; exact cell_10_7
  · rw [h]; exact cell_10_8
  · rw [h]; exact cell_10_9
  · rw [h]; exact cell_10_10
  · rw [h]; exact cell_10_11
  · rw [h]; exact cell_10_12
  · rw [h]; exact cell_10_13
  · rw [h]; exact cell_10_14
  · rw [h]; exact cell_10_15
  · rw [h]; exact cell_10_16
  · rw [h]; exact cell_10_17
  · rw [h]; exact cell_10_18
  · rw [h]; exact cell_10_19
  · rw [h]; exact cell_10_20
  · rw [h]; exact cell_10_21
  · rw [h]; exact cell_10_22
  · rw [h]; exact cell_10_23
#print axioms row10
end D6Direct522Checks
