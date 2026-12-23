import D6CleanActualEarlyRoots
namespace AtlasD6ActualEarlyRoots
open D6FormalActualPorts D6Tag1ActualProjective D6PhysicalMovingInputs D6Tag1ActualUpperPorts
variable {A:Type*}[CommRing A]
theorem project_den (d raw:Fin 364→A)(q x z:A)(j:Fin 4)(isy:Bool):
 (projectXY d raw q j (pConst z) (pConst x) isy).1.den =
 fun i=>(unitPort (A:=A) (cRead j)).den i+(unitPort (A:=A) (iRead j)).den i := by
 funext i
 simp [projectXY,xyStart,projInv,zInput,physInv,physCenter,pAdd,pMul,pConst,unitPort]
theorem y_plus_two_num (d raw:Fin 364→A)(q y z:A)(j:Fin 4):
 (pAdd d (projectXY d raw q j (pConst z) (pConst y) true).1 (pConst 2)).num =
 raw (cRead j)*(raw (iRead j)*y)+q*raw (ryRead j)*d (iRead j)+2*(d (cRead j)*d (iRead j)) := by
 let Y:Port (Fin 364) A := (projectXY d raw q j (pConst z) (pConst y) true).1
 change (pAdd d Y (pConst 2)).num=_
 have hd:Y.den=fun i=>(unitPort (A:=A) (cRead j)).den i+(unitPort (A:=A) (iRead j)).den i:=project_den d raw q y z j true
 have hn:Y.num=raw (cRead j)*(raw (iRead j)*y)+q*raw (ryRead j)*d (iRead j):=project_num d raw q y z j true
 simp only [pAdd,pConst,max_zero,flat,Nat.sub_self,Nat.sub_zero,mon_zero,mul_one,hn,hd,mon_add,mon_unit]
theorem f3_num (d raw:Fin 364→A)(q y z:A):
 (f3Value d raw q (projectXY d raw q 3 (pConst z) (pConst y) true).1).num =
 d 171-4*(raw 171*(d (cRead 3)*d (iRead 3))) := by
 let Y:Port (Fin 364) A := (projectXY d raw q 3 (pConst z) (pConst y) true).1
 have hd:Y.den=fun i=>(unitPort (A:=A) (cRead 3)).den i+(unitPort (A:=A) (iRead 3)).den i:=project_den d raw q y z 3 true
 change (f3Value d raw q Y).num=_
 simp [f3Value,y3Inv,invFixed,physInv,pAdd,pNeg,pMul,pConst,flat,hd,mon_add,mon_unit,mon_zero,unitPort,m]
 change d 171 + -(4*(raw 171*m d (fun i=>(unitPort (A:=A) (cRead 3)).den i+(unitPort (A:=A) (iRead 3)).den i))) = _
 rw [mon_add,mon_unit,mon_unit]
 ring
#print axioms project_den
#print axioms y_plus_two_num
#print axioms f3_num
end AtlasD6ActualEarlyRoots