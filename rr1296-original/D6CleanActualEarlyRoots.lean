import D6CleanActualPointNorm
namespace AtlasD6ActualEarlyRoots
open D6FormalActualPorts D6Tag1ActualProjective D6PhysicalMovingInputs D6Tag1ActualUpperPorts
variable {A:Type*}[CommRing A]
lemma mon_zero (d:Fin 364→A):m d (fun _=>0)=1:=by simp [m]
lemma mon_unit (d:Fin 364→A)(j:Fin 364):m d (unitPort (A:=A) j).den=d j := by
 unfold m
 rw [Finset.prod_eq_single j]
 · simp [unitPort]
 · intro k _ hk
   simp [unitPort,hk]
 · simp
theorem project_num (d raw:Fin 364→A)(q x z:A)(j:Fin 4)(isy:Bool):
 (projectXY d raw q j (pConst z) (pConst x) isy).1.num =
 raw (cRead j)*(raw (iRead j)*x)+q*raw (if isy then ryRead j else rxRead j)*d (iRead j) := by
 simp [projectXY,xyStart,projInv,zInput,physInv,physCenter,pAdd,pMul,pConst,unitPort,flat,m]
#print axioms project_num
end AtlasD6ActualEarlyRoots