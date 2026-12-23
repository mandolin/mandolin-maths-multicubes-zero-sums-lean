import D6CleanPolyBankLow
namespace AtlasD6FourMap
open AtlasD6PortMap AtlasD6PortOpsMap D6FormalActualPorts D6Tag1ActualProjective D6PhysicalMovingInputs D6Tag1ActualUpperPorts D6ActualMovingRest D6ActualMovingTwo D6ActualVmat D6ActualProjectedTagOne D6PhysicalActualELiteral
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
local notation "PB" => Port (Fin 364) B
lemma inv1 (f:A→+*B)(d:Fin 364→A)(j:Fin 364)(x:PA)(η ξ:A):
 portMap f (physInv d j x η ξ).1=(physInv (f∘d) j (portMap f x) (f η) (f ξ)).1 :=
 congrArg Prod.fst (inv_map f d j x η ξ)
lemma inv2 (f:A→+*B)(d:Fin 364→A)(j:Fin 364)(x:PA)(η ξ:A):
 portMap f (physInv d j x η ξ).2=(physInv (f∘d) j (portMap f x) (f η) (f ξ)).2 :=
 congrArg Prod.snd (inv_map f d j x η ξ)
lemma center1 (f:A→+*B)(d:Fin 364→A)(j:Fin 364)(x:PA)(q η ξ v:A):
 portMap f (physCenter d j x q η ξ v).1=(physCenter (f∘d) j (portMap f x) (f q) (f η) (f ξ) (f v)).1 :=
 congrArg Prod.fst (center_map f d j x q η ξ v)
lemma center2 (f:A→+*B)(d:Fin 364→A)(j:Fin 364)(x:PA)(q η ξ v:A):
 portMap f (physCenter d j x q η ξ v).2=(physCenter (f∘d) j (portMap f x) (f q) (f η) (f ξ) (f v)).2 :=
 congrArg Prod.snd (center_map f d j x q η ξ v)
lemma projectXY_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(j:Fin 4)(z x:PA)(isy:Bool):
 portMap f (projectXY d raw q j z x isy).1=(projectXY (f∘d) (f∘raw) (f q) j (portMap f z) (portMap f x) isy).1 := by
 unfold projectXY xyStart projInv zInput
 rw [center1,mul_map,inv1,mul_map,const_map,map_natCast]
 rfl
def portFourMap (f:A→+*B)(P:FourLowerPorts A):FourLowerPorts B :=
 ⟨portMap f∘P.x,portMap f∘P.y,portMap f∘P.z,portMap f∘P.E⟩
theorem fourD_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(P:FourLowerPorts A)(j:Fin 4)(k:Fin (width j+1)):
 portMap f (fourStageD d raw q P j k)=fourStageD (f∘d) (f∘raw) (f q) (portFourMap f P) j k := by
 fin_cases j
 · change portMap f (dt0 (projectXY d raw q 0 (P.z 0) (P.y 0) true).1 k)=dt0 (projectXY (f∘d) (f∘raw) (f q) 0 (portMap f (P.z 0)) (portMap f (P.y 0)) true).1 k
   fin_cases k <;> (first | exact (const_map f (0:A)).trans (congrArg pConst (map_zero f)) | exact (const_map f (1:A)).trans (congrArg pConst (map_one f)) | simp [dt0,mul_map,const_map,projectXY_map,map_ofNat])
 · change portMap f (dt1 d raw q (projectXY d raw q 1 (P.z 1) (P.y 1) true).1 k)=dt1 (f∘d) (f∘raw) (f q) (projectXY (f∘d) (f∘raw) (f q) 1 (portMap f (P.z 1)) (portMap f (P.y 1)) true).1 k
   fin_cases k <;> (first | exact (const_map f (0:A)).trans (congrArg pConst (map_zero f)) | exact (const_map f (1:A)).trans (congrArg pConst (map_one f)) | simp [dt1,y1Inv,invFixed,mul_map,const_map,inv1,projectXY_map,map_ofNat])
 · change portMap f (dt2 (projectXY d raw q 2 (P.z 2) (P.y 2) true).1 k)=dt2 (projectXY (f∘d) (f∘raw) (f q) 2 (portMap f (P.z 2)) (portMap f (P.y 2)) true).1 k
   fin_cases k
   · exact const_map f (64:A) |>.trans (congrArg pConst (map_ofNat f 64))
   · exact const_map f (0:A) |>.trans (congrArg pConst (map_zero f))
   · exact const_map f (0:A) |>.trans (congrArg pConst (map_zero f))
   · change portMap f (pMul (pConst 16) (projectXY d raw q 2 (P.z 2) (P.y 2) true).1)=_
     rw [mul_map,const_map,map_ofNat,projectXY_map];rfl
   · exact const_map f (0:A) |>.trans (congrArg pConst (map_zero f))
   · exact const_map f (0:A) |>.trans (congrArg pConst (map_zero f))
   · exact const_map f (1:A) |>.trans (congrArg pConst (map_one f))
 · change portMap f (dt3 d raw q (projectXY d raw q 3 (P.z 3) (P.y 3) true).1 k)=dt3 (f∘d) (f∘raw) (f q) (projectXY (f∘d) (f∘raw) (f q) 3 (portMap f (P.z 3)) (portMap f (P.y 3)) true).1 k
   fin_cases k <;> (first | exact (const_map f (0:A)).trans (congrArg pConst (map_zero f)) | exact (const_map f (1:A)).trans (congrArg pConst (map_one f)) | simp [dt3,f3Value,y3Inv,invFixed,mul_map,add_map,neg_map,const_map,inv1,projectXY_map,map_ofNat])
#print axioms fourD_map
end AtlasD6FourMap