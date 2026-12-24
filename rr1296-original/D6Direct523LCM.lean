import D6Direct523
namespace D6Direct523LCM
open D6Direct523 D6DirectWeightedBasisCore
set_option maxHeartbeats 0
set_option maxRecDepth 30000
def coord (x:Six Int)(i:Nat):Int:=match i with
 | 0=>x.lo.a | 1=>x.lo.b | 2=>x.lo.c
 | 3=>x.hi.a | 4=>x.hi.b | _=>x.hi.c
-- The integer Bézout check is enough for minimal denominator clearing.
theorem minimal_of_bezout (d m a b c x y:Int)
 (h:a*d+b*x+c*y=1)(hx:d∣m*x)(hy:d∣m*y):d∣m:=by
 obtain ⟨u,hu⟩:=hx
 obtain ⟨v,hv⟩:=hy
 refine ⟨a*m+b*u+c*v,?_⟩
 calc
   m = a*d*m+b*(m*x)+c*(m*y) := by grind
   _ = d*(a*m+b*u+c*v) := by rw [hu,hv];grind
#print axioms minimal_of_bezout
theorem cert0: (-95)*(lc[0]?.getD 0)+(-3830939)*coord (colAt 12 0) 2+0*coord (colAt 0 0) 0=1:=by
 change (-95)*(lc[0]?.getD 0)+(-3830939)*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[0]?.getD [])) (D6Direct522Data.lookup 12 d0)) 2+0*coord (add6 (D6Direct522Data.lookup 0 (D6Direct522Data.cols[0]?.getD [])) (D6Direct522Data.lookup 0 d0)) 0=1
 rw [D6Direct522Slim.c0_exact]
 decide +kernel
#print axioms cert0
theorem cert1: 8238639314078894*(lc[1]?.getD 0)+(-97480973543385459762)*coord (colAt 10 1) 0+(-3)*coord (colAt 12 1) 2=1:=by
 change 8238639314078894*(lc[1]?.getD 0)+(-97480973543385459762)*coord (add6 (D6Direct522Data.lookup 10 (D6Direct522Data.cols[1]?.getD [])) (D6Direct522Data.lookup 10 d1)) 0+(-3)*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[1]?.getD [])) (D6Direct522Data.lookup 12 d1)) 2=1
 rw [D6Direct522Slim.c1_exact]
 decide +kernel
#print axioms cert1
theorem cert2: 26785*(lc[2]?.getD 0)+790032649*coord (colAt 12 2) 2+0*coord (colAt 0 2) 0=1:=by
 change 26785*(lc[2]?.getD 0)+790032649*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[2]?.getD [])) (D6Direct522Data.lookup 12 d2)) 2+0*coord (add6 (D6Direct522Data.lookup 0 (D6Direct522Data.cols[2]?.getD [])) (D6Direct522Data.lookup 0 d2)) 0=1
 rw [D6Direct522Slim.c2_exact]
 decide +kernel
#print axioms cert2
theorem cert3: 15723441471939552*(lc[3]?.getD 0)+(-142872231227781177356)*coord (colAt 10 3) 2+1*coord (colAt 12 3) 2=1:=by
 change 15723441471939552*(lc[3]?.getD 0)+(-142872231227781177356)*coord (add6 (D6Direct522Data.lookup 10 (D6Direct522Data.cols[3]?.getD [])) (D6Direct522Data.lookup 10 d3)) 2+1*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[3]?.getD [])) (D6Direct522Data.lookup 12 d3)) 2=1
 rw [D6Direct522Slim.c3_exact]
 decide +kernel
#print axioms cert3
theorem cert4: (-22573)*(lc[4]?.getD 0)+(-260065293)*coord (colAt 12 4) 0+0*coord (colAt 0 4) 0=1:=by
 change (-22573)*(lc[4]?.getD 0)+(-260065293)*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[4]?.getD [])) (D6Direct522Data.lookup 12 d4)) 0+0*coord (add6 (D6Direct522Data.lookup 0 (D6Direct522Data.cols[4]?.getD [])) (D6Direct522Data.lookup 0 d4)) 0=1
 rw [D6Direct522Slim.c4_exact]
 decide +kernel
#print axioms cert4
theorem cert5: 49886092377976501*(lc[5]?.getD 0)+(-397880037610270805659)*coord (colAt 10 5) 2+(-1)*coord (colAt 12 5) 0=1:=by
 change 49886092377976501*(lc[5]?.getD 0)+(-397880037610270805659)*coord (add6 (D6Direct522Data.lookup 10 (D6Direct522Data.cols[5]?.getD [])) (D6Direct522Data.lookup 10 d5)) 2+(-1)*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[5]?.getD [])) (D6Direct522Data.lookup 12 d5)) 0=1
 rw [D6Direct522Slim.c5_exact]
 decide +kernel
#print axioms cert5
theorem cert6: 1536*(lc[6]?.getD 0)+(-210648697)*coord (colAt 12 6) 2+0*coord (colAt 0 6) 0=1:=by
 change 1536*(lc[6]?.getD 0)+(-210648697)*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[6]?.getD [])) (D6Direct522Data.lookup 12 d6)) 2+0*coord (add6 (D6Direct522Data.lookup 0 (D6Direct522Data.cols[6]?.getD [])) (D6Direct522Data.lookup 0 d6)) 0=1
 rw [D6Direct522Slim.c6_exact]
 decide +kernel
#print axioms cert6
theorem cert7: 487546582128610689*(lc[7]?.getD 0)+(-1823076155384884912037)*coord (colAt 10 7) 0+(-7)*coord (colAt 25 7) 0=1:=by
 change 487546582128610689*(lc[7]?.getD 0)+(-1823076155384884912037)*coord (add6 (D6Direct522Data.lookup 10 (D6Direct522Data.cols[7]?.getD [])) (D6Direct522Data.lookup 10 d7)) 0+(-7)*coord (add6 (D6Direct522Data.lookup 25 (D6Direct522Data.cols[7]?.getD [])) (D6Direct522Data.lookup 25 d7)) 0=1
 rw [D6Direct522Slim.c7_exact]
 decide +kernel
#print axioms cert7
theorem cert8: 5818176*(lc[8]?.getD 0)+(-1737929842488)*coord (colAt 12 8) 2+(-1)*coord (colAt 26 8) 0=1:=by
 change 5818176*(lc[8]?.getD 0)+(-1737929842488)*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[8]?.getD [])) (D6Direct522Data.lookup 12 d8)) 2+(-1)*coord (add6 (D6Direct522Data.lookup 26 (D6Direct522Data.cols[8]?.getD [])) (D6Direct522Data.lookup 26 d8)) 0=1
 rw [D6Direct522Slim.c8_exact]
 decide +kernel
#print axioms cert8
theorem cert9: (-95306392205104610)*(lc[9]?.getD 0)+(-2665293913359575081982)*coord (colAt 10 9) 2+9*coord (colAt 27 9) 0=1:=by
 change (-95306392205104610)*(lc[9]?.getD 0)+(-2665293913359575081982)*coord (add6 (D6Direct522Data.lookup 10 (D6Direct522Data.cols[9]?.getD [])) (D6Direct522Data.lookup 10 d9)) 2+9*coord (add6 (D6Direct522Data.lookup 27 (D6Direct522Data.cols[9]?.getD [])) (D6Direct522Data.lookup 27 d9)) 0=1
 rw [D6Direct522Slim.c9_exact]
 decide +kernel
#print axioms cert9
theorem cert10: 163901934*(lc[10]?.getD 0)+2083368622923*coord (colAt 12 10) 0+(-1)*coord (colAt 28 10) 0=1:=by
 change 163901934*(lc[10]?.getD 0)+2083368622923*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[10]?.getD [])) (D6Direct522Data.lookup 12 d10)) 0+(-1)*coord (add6 (D6Direct522Data.lookup 28 (D6Direct522Data.cols[10]?.getD [])) (D6Direct522Data.lookup 28 d10)) 0=1
 rw [D6Direct522Slim.c10_exact]
 decide +kernel
#print axioms cert10
theorem cert11: (-67722458071619694)*(lc[11]?.getD 0)+(-1251545419240981865259)*coord (colAt 10 11) 1+73*coord (colAt 29 11) 0=1:=by
 change (-67722458071619694)*(lc[11]?.getD 0)+(-1251545419240981865259)*coord (add6 (D6Direct522Data.lookup 10 (D6Direct522Data.cols[11]?.getD [])) (D6Direct522Data.lookup 10 d11)) 1+73*coord (add6 (D6Direct522Data.lookup 29 (D6Direct522Data.cols[11]?.getD [])) (D6Direct522Data.lookup 29 d11)) 0=1
 rw [D6Direct522Slim.c11_exact]
 decide +kernel
#print axioms cert11
theorem cert12: 7489*(lc[12]?.getD 0)+(-609102941)*coord (colAt 12 12) 0+0*coord (colAt 0 12) 0=1:=by
 change 7489*(lc[12]?.getD 0)+(-609102941)*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[12]?.getD [])) (D6Direct522Data.lookup 12 d12)) 0+0*coord (add6 (D6Direct522Data.lookup 0 (D6Direct522Data.cols[12]?.getD [])) (D6Direct522Data.lookup 0 d12)) 0=1
 rw [D6Direct522Slim.c12_exact]
 decide +kernel
#print axioms cert12
theorem cert13: (-32017895888275)*(lc[13]?.getD 0)+1630161406974461415*coord (colAt 10 13) 1+(-1)*coord (colAt 12 13) 0=1:=by
 change (-32017895888275)*(lc[13]?.getD 0)+1630161406974461415*coord (add6 (D6Direct522Data.lookup 10 (D6Direct522Data.cols[13]?.getD [])) (D6Direct522Data.lookup 10 d13)) 1+(-1)*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[13]?.getD [])) (D6Direct522Data.lookup 12 d13)) 0=1
 rw [D6Direct522Slim.c13_exact]
 decide +kernel
#print axioms cert13
theorem cert14: (-5121)*(lc[14]?.getD 0)+(-312910801)*coord (colAt 12 14) 2+0*coord (colAt 0 14) 0=1:=by
 change (-5121)*(lc[14]?.getD 0)+(-312910801)*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[14]?.getD [])) (D6Direct522Data.lookup 12 d14)) 2+0*coord (add6 (D6Direct522Data.lookup 0 (D6Direct522Data.cols[14]?.getD [])) (D6Direct522Data.lookup 0 d14)) 0=1
 rw [D6Direct522Slim.c14_exact]
 decide +kernel
#print axioms cert14
theorem cert15: 48198167410950*(lc[15]?.getD 0)+(-26611966256934600225)*coord (colAt 10 15) 0+(-1)*coord (colAt 12 15) 2=1:=by
 change 48198167410950*(lc[15]?.getD 0)+(-26611966256934600225)*coord (add6 (D6Direct522Data.lookup 10 (D6Direct522Data.cols[15]?.getD [])) (D6Direct522Data.lookup 10 d15)) 0+(-1)*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[15]?.getD [])) (D6Direct522Data.lookup 12 d15)) 2=1
 rw [D6Direct522Slim.c15_exact]
 decide +kernel
#print axioms cert15
theorem cert16: 577560694*(lc[16]?.getD 0)+45473690422389*coord (colAt 12 16) 2+1*coord (colAt 34 16) 0=1:=by
 change 577560694*(lc[16]?.getD 0)+45473690422389*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[16]?.getD [])) (D6Direct522Data.lookup 12 d16)) 2+1*coord (add6 (D6Direct522Data.lookup 34 (D6Direct522Data.cols[16]?.getD [])) (D6Direct522Data.lookup 34 d16)) 0=1
 rw [D6Direct522Slim.c16_exact]
 decide +kernel
#print axioms cert16
theorem cert17: (-100614152685564662)*(lc[17]?.getD 0)+2106882627651402043821*coord (colAt 10 17) 2+(-7)*coord (colAt 35 17) 0=1:=by
 change (-100614152685564662)*(lc[17]?.getD 0)+2106882627651402043821*coord (add6 (D6Direct522Data.lookup 10 (D6Direct522Data.cols[17]?.getD [])) (D6Direct522Data.lookup 10 d17)) 2+(-7)*coord (add6 (D6Direct522Data.lookup 35 (D6Direct522Data.cols[17]?.getD [])) (D6Direct522Data.lookup 35 d17)) 0=1
 rw [D6Direct522Slim.c17_exact]
 decide +kernel
#print axioms cert17
theorem cert18: (-183608208)*(lc[18]?.getD 0)+(-7363628692308)*coord (colAt 12 18) 2+(-1)*coord (colAt 36 18) 0=1:=by
 change (-183608208)*(lc[18]?.getD 0)+(-7363628692308)*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[18]?.getD [])) (D6Direct522Data.lookup 12 d18)) 2+(-1)*coord (add6 (D6Direct522Data.lookup 36 (D6Direct522Data.cols[18]?.getD [])) (D6Direct522Data.lookup 36 d18)) 0=1
 rw [D6Direct522Slim.c18_exact]
 decide +kernel
#print axioms cert18
theorem cert19: 65772080610971022*(lc[19]?.getD 0)+(-748769154438488707637)*coord (colAt 10 19) 2+9*coord (colAt 37 19) 0=1:=by
 change 65772080610971022*(lc[19]?.getD 0)+(-748769154438488707637)*coord (add6 (D6Direct522Data.lookup 10 (D6Direct522Data.cols[19]?.getD [])) (D6Direct522Data.lookup 10 d19)) 2+9*coord (add6 (D6Direct522Data.lookup 37 (D6Direct522Data.cols[19]?.getD [])) (D6Direct522Data.lookup 37 d19)) 0=1
 rw [D6Direct522Slim.c19_exact]
 decide +kernel
#print axioms cert19
theorem cert20: (-47874078)*(lc[20]?.getD 0)+(-1981845528642)*coord (colAt 12 20) 2+(-5)*coord (colAt 38 20) 0=1:=by
 change (-47874078)*(lc[20]?.getD 0)+(-1981845528642)*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[20]?.getD [])) (D6Direct522Data.lookup 12 d20)) 2+(-5)*coord (add6 (D6Direct522Data.lookup 38 (D6Direct522Data.cols[20]?.getD [])) (D6Direct522Data.lookup 38 d20)) 0=1
 rw [D6Direct522Slim.c20_exact]
 decide +kernel
#print axioms cert20
theorem cert21: (-1472406975315525)*(lc[21]?.getD 0)+20313820634424159923*coord (colAt 10 21) 0+109*coord (colAt 39 21) 0=1:=by
 change (-1472406975315525)*(lc[21]?.getD 0)+20313820634424159923*coord (add6 (D6Direct522Data.lookup 10 (D6Direct522Data.cols[21]?.getD [])) (D6Direct522Data.lookup 10 d21)) 0+109*coord (add6 (D6Direct522Data.lookup 39 (D6Direct522Data.cols[21]?.getD [])) (D6Direct522Data.lookup 39 d21)) 0=1
 rw [D6Direct522Slim.c21_exact]
 decide +kernel
#print axioms cert21
theorem cert22: 14769152*(lc[22]?.getD 0)+42369780238172*coord (colAt 12 22) 2+(-33)*coord (colAt 40 22) 0=1:=by
 change 14769152*(lc[22]?.getD 0)+42369780238172*coord (add6 (D6Direct522Data.lookup 12 (D6Direct522Data.cols[22]?.getD [])) (D6Direct522Data.lookup 12 d22)) 2+(-33)*coord (add6 (D6Direct522Data.lookup 40 (D6Direct522Data.cols[22]?.getD [])) (D6Direct522Data.lookup 40 d22)) 0=1
 rw [D6Direct522Slim.c22_exact]
 decide +kernel
#print axioms cert22
theorem cert23: (-15676651007420568)*(lc[23]?.getD 0)+(-757346127515947828767)*coord (colAt 10 23) 2+(-695)*coord (colAt 41 23) 0=1:=by
 change (-15676651007420568)*(lc[23]?.getD 0)+(-757346127515947828767)*coord (add6 (D6Direct522Data.lookup 10 (D6Direct522Data.cols[23]?.getD [])) (D6Direct522Data.lookup 10 d23)) 2+(-695)*coord (add6 (D6Direct522Data.lookup 41 (D6Direct522Data.cols[23]?.getD [])) (D6Direct522Data.lookup 41 d23)) 0=1
 rw [D6Direct522Slim.c23_exact]
 decide +kernel
#print axioms cert23
end D6Direct523LCM

