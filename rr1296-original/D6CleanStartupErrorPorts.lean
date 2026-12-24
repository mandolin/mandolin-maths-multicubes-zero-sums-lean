import D6CleanActualNExpr
namespace AtlasD6StartupErrorPorts
open D6FormalActualPorts D6PhysicalH0Exact D6Tag1ActualUpperPorts D6Tag1FixedDV
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
def euPort (d raw:Fin 364→A)(q b bU eU:A):PT:=
 let rr:=fixedLead137 d raw q b
 let a:=rr.1
 let t:=rr.2
 let U:=pMul a (pConst bU)
 let du:=(physCenter d 139 U q (raw 139) (raw 140) (raw 141)).2
 let qt:=pMul (pConst q) t
 let qdu:=pMul (pConst q) du
 pAdd d (pAdd d (pMul (pPow a 3) (pConst eU))
 (pMul (pMul (pConst 2) t) (pAdd d (pConst 3) (pMul qt (pAdd d (pConst 3) qt)))))
 (pMul du (pAdd d (pMul (pConst 3) (pPow U 2)) (pMul qdu (pAdd d (pMul (pConst 3) U) qdu))))
def eiPort (d raw:Fin 364→A)(q b bI eI:A):PT:=
 let rr:=fixedLead137 d raw q b
 let a:=rr.1
 let t:=rr.2
 let I:=pMul a (pConst bI)
 let di:=(physCenter d 139 I q (raw 139) (raw 140) (raw 142)).2
 let qt:=pMul (pConst q) t
 let qdi:=pMul (pConst q) di
 pAdd d (pAdd d (pMul (pPow a 2) (pConst eI)) (pNeg (pMul t (pAdd d (pConst 2) qt))))
 (pMul di (pAdd d (pMul (pConst 2) I) qdi))
theorem error_ports (φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)
 (q b bU bI eU eI:A)(h137:d 137=raw 137*b+raw 138*q)(h139:d 139=raw 139+raw 140*q)
 (hU:bU^3-2*b^3=q*eU)(hI:bI^2+b^2=q*eI):
 (value φ d (actual_u_from_lower d raw q b bU))^3=2+value φ d (pConst q)*value φ d (euPort d raw q b bU eU) ∧
 (value φ d (actual_i_from_lower d raw q b bI))^2= -1+value φ d (pConst q)*value φ d (eiPort d raw q b bI eI) := by
 have H:=centered_fixed_errors φ d raw hd q b bU bI h137 h139 eU eI hU hI
 simpa only [euPort,eiPort,value_add φ d _ _ hd,value_neg,value_mul,value_pow,value_const,map_ofNat,sub_eq_add_neg] using H
#print axioms error_ports
end AtlasD6StartupErrorPorts