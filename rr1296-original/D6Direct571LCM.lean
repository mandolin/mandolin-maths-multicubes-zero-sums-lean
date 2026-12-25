import D6Direct571Data
import D6Direct523LCM
namespace D6Direct571LCM
open D6Direct571Data D6DirectWeightedBasisCore
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem cert0:(0)*(lc[0]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 0 0) 1+(-1)*D6Direct523LCM.coord (colAt 10 0) 2=1:=by
 unfold colAt
 rw [c0_exact]
 decide +kernel
#print axioms cert0
theorem cert1:(0)*(lc[1]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 1 1) 1+(-1)*D6Direct523LCM.coord (colAt 11 1) 2=1:=by
 unfold colAt
 rw [c1_exact]
 decide +kernel
#print axioms cert1
theorem cert2:(0)*(lc[2]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 2 2) 1+(1)*D6Direct523LCM.coord (colAt 11 2) 1=1:=by
 unfold colAt
 rw [c2_exact]
 decide +kernel
#print axioms cert2
theorem cert3:(0)*(lc[3]?.getD 0)+(-1)*D6Direct523LCM.coord (colAt 3 3) 2+(85)*D6Direct523LCM.coord (colAt 10 3) 2=1:=by
 unfold colAt
 rw [c3_exact]
 decide +kernel
#print axioms cert3
theorem cert4:(0)*(lc[4]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 3 4) 2+(1)*D6Direct523LCM.coord (colAt 11 4) 2=1:=by
 unfold colAt
 rw [c4_exact]
 decide +kernel
#print axioms cert4
theorem cert5:(0)*(lc[5]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 3 5) 2+(1)*D6Direct523LCM.coord (colAt 9 5) 2=1:=by
 unfold colAt
 rw [c5_exact]
 decide +kernel
#print axioms cert5
theorem cert6:(0)*(lc[6]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 4 6) 2+(1)*D6Direct523LCM.coord (colAt 10 6) 2=1:=by
 unfold colAt
 rw [c6_exact]
 decide +kernel
#print axioms cert6
theorem cert7:(0)*(lc[7]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 5 7) 2+(1)*D6Direct523LCM.coord (colAt 11 7) 2=1:=by
 unfold colAt
 rw [c7_exact]
 decide +kernel
#print axioms cert7
theorem cert8:(0)*(lc[8]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 3 8) 2+(1)*D6Direct523LCM.coord (colAt 23 8) 0=1:=by
 unfold colAt
 rw [c8_exact]
 decide +kernel
#print axioms cert8
theorem cert9:(0)*(lc[9]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 3 9) 2+(1)*D6Direct523LCM.coord (colAt 24 9) 0=1:=by
 unfold colAt
 rw [c9_exact]
 decide +kernel
#print axioms cert9
theorem cert10:(0)*(lc[10]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 3 10) 1+(1)*D6Direct523LCM.coord (colAt 25 10) 0=1:=by
 unfold colAt
 rw [c10_exact]
 decide +kernel
#print axioms cert10
theorem cert11:(0)*(lc[11]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 3 11) 1+(1)*D6Direct523LCM.coord (colAt 26 11) 0=1:=by
 unfold colAt
 rw [c11_exact]
 decide +kernel
#print axioms cert11
theorem cert12:(0)*(lc[12]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 3 12) 1+(1)*D6Direct523LCM.coord (colAt 27 12) 0=1:=by
 unfold colAt
 rw [c12_exact]
 decide +kernel
#print axioms cert12
theorem cert13:(0)*(lc[13]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 0 13) 2+(-1)*D6Direct523LCM.coord (colAt 11 13) 1=1:=by
 unfold colAt
 rw [c13_exact]
 decide +kernel
#print axioms cert13
theorem cert14:(0)*(lc[14]?.getD 0)+(1)*D6Direct523LCM.coord (colAt 1 14) 2+(171)*D6Direct523LCM.coord (colAt 10 14) 2=1:=by
 unfold colAt
 rw [c14_exact]
 decide +kernel
#print axioms cert14
theorem cert15:(0)*(lc[15]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 2 15) 2+(-1)*D6Direct523LCM.coord (colAt 11 15) 2=1:=by
 unfold colAt
 rw [c15_exact]
 decide +kernel
#print axioms cert15
theorem cert16:(0)*(lc[16]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 5 16) 1+(-1)*D6Direct523LCM.coord (colAt 11 16) 1=1:=by
 unfold colAt
 rw [c16_exact]
 decide +kernel
#print axioms cert16
theorem cert17:(0)*(lc[17]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 3 17) 1+(1)*D6Direct523LCM.coord (colAt 32 17) 0=1:=by
 unfold colAt
 rw [c17_exact]
 decide +kernel
#print axioms cert17
theorem cert18:(0)*(lc[18]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 3 18) 1+(1)*D6Direct523LCM.coord (colAt 33 18) 0=1:=by
 unfold colAt
 rw [c18_exact]
 decide +kernel
#print axioms cert18
theorem cert19:(0)*(lc[19]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 3 19) 1+(1)*D6Direct523LCM.coord (colAt 34 19) 0=1:=by
 unfold colAt
 rw [c19_exact]
 decide +kernel
#print axioms cert19
theorem cert20:(0)*(lc[20]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 3 20) 1+(1)*D6Direct523LCM.coord (colAt 35 20) 0=1:=by
 unfold colAt
 rw [c20_exact]
 decide +kernel
#print axioms cert20
theorem cert21:(0)*(lc[21]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 3 21) 2+(1)*D6Direct523LCM.coord (colAt 36 21) 0=1:=by
 unfold colAt
 rw [c21_exact]
 decide +kernel
#print axioms cert21
theorem cert22:(0)*(lc[22]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 3 22) 2+(1)*D6Direct523LCM.coord (colAt 37 22) 0=1:=by
 unfold colAt
 rw [c22_exact]
 decide +kernel
#print axioms cert22
theorem cert23:(0)*(lc[23]?.getD 0)+(0)*D6Direct523LCM.coord (colAt 3 23) 1+(1)*D6Direct523LCM.coord (colAt 38 23) 0=1:=by
 unfold colAt
 rw [c23_exact]
 decide +kernel
#print axioms cert23
end D6Direct571LCM
