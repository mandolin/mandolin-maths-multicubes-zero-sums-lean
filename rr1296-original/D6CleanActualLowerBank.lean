import D6CleanEarlyRootsLate
namespace AtlasD6ActualLowerBank
open D6FormalActualPorts D6Tag1ActualProjective D6PhysicalMovingInputs D6Tag1ActualUpperPorts AtlasD6ActualEarlyRoots
variable {A:Type*}[CommRing A]
def early (base raw:Fin 364→A)(q:A)(z:Fin 4→A)(i:Fin 364):A :=
 if i=143 then raw 143*((band 0:A)*z 0)+raw 144*q else
 if i=145 then raw 145+raw 146*q else
 if i=149 then raw 149*((band 1:A)*z 1)+raw 150*q else
 if i=151 then raw 151+raw 152*q else
 if i=155 then raw 155*((band 2:A)*z 2)+raw 156*q else
 if i=157 then raw 157+raw 158*q else
 if i=161 then raw 161*((band 3:A)*z 3)+raw 162*q else
 if i=163 then raw 163+raw 164*q else base i
def pn (d raw:Fin 364→A)(q x:A)(j:Fin 4)(isy:Bool):A :=
 raw (cRead j)*(raw (iRead j)*x)+q*raw (if isy then ryRead j else rxRead j)*d (iRead j)
def a171 (d raw:Fin 364→A)(q y:A):A:=
 raw 171*(pn d raw q y 3 true+2*(d (cRead 3)*d (iRead 3)))+raw 172*q
def lower (base raw:Fin 364→A)(q:A)(x y z:Fin 4→A)(i:Fin 364):A :=
 let d:=early base raw q z
 if i=167 then raw 167*pn d raw q (y 1) 1 true+raw 168*q else
 if i=169 then raw 169*pn d raw q (x 2) 2 false+raw 170*q else
 if i=171 then a171 d raw q (y 3) else
 if i=173 then raw 173*(a171 d raw q (y 3)-4*(raw 171*(d (cRead 3)*d (iRead 3))))+raw 174*q else d i
theorem lower_i (base raw:Fin 364→A)(q:A)(x y z:Fin 4→A)(j:Fin 4):
 lower base raw q x y z (iRead j) = raw (iRead j)*(zInput j (pConst (z j))).num+raw (iNext j)*q := by
 fin_cases j <;> simp [lower,early,iRead,iNext,zInput,pConst,pMul]
theorem lower_c (base raw:Fin 364→A)(q:A)(x y z:Fin 4→A)(j:Fin 4):
 lower base raw q x y z (cRead j) = raw (cRead j)+raw (cNext j)*q := by
 fin_cases j <;> simp [lower,early,cRead,cNext]
theorem lower_old_i (base raw:Fin 364→A)(q:A)(x y z:Fin 4→A)(j:Fin 4):
 lower base raw q x y z (iRead j)=early base raw q z (iRead j) := by fin_cases j <;> simp [lower,iRead]
theorem lower_old_c (base raw:Fin 364→A)(q:A)(x y z:Fin 4→A)(j:Fin 4):
 lower base raw q x y z (cRead j)=early base raw q z (cRead j) := by fin_cases j <;> simp [lower,cRead]
theorem lower_late (base raw:Fin 364→A)(q:A)(x y z e:Fin 4→A):
 let d:=lower base raw q x y z
 let p:=fun j=>projective d raw q j (pConst (x j)) (pConst (y j)) (pConst (z j)) (pConst (e j))
 d 167=raw 167*(p 1).2.1.num+raw 168*q ∧
 d 169=raw 169*(p 2).1.num+raw 170*q ∧
 d 171=raw 171*(pAdd d (p 3).2.1 (pConst 2)).num+raw 172*q ∧
 d 173=raw 173*(f3Value d raw q (p 3).2.1).num+raw 174*q := by
 dsimp only
 change _=raw 167*(projectXY _ raw q 1 (pConst (z 1)) (pConst (y 1)) true).1.num+_ ∧
 _=raw 169*(projectXY _ raw q 2 (pConst (z 2)) (pConst (x 2)) false).1.num+_ ∧
 _=raw 171*(pAdd _ (projectXY _ raw q 3 (pConst (z 3)) (pConst (y 3)) true).1 (pConst 2)).num+_ ∧
 _=raw 173*(f3Value _ raw q (projectXY _ raw q 3 (pConst (z 3)) (pConst (y 3)) true).1).num+_
 rw [project_num,project_num,y_plus_two_num,f3_num]
 simp only [lower_old_c,lower_old_i]
 simp [lower,pn,a171]
#print axioms lower_i
#print axioms lower_c
#print axioms lower_late
end AtlasD6ActualLowerBank