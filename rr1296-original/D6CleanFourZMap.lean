import D6CleanPolySupportFull
namespace AtlasD6FourZMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap D6FormalActualPorts D6Tag1ActualProjective D6PhysicalMovingInputs D6Tag1ActualUpperPorts D6ActualMovingRest D6ActualMovingTwo D6ActualVmat D6ActualProjectedTagOne D6PhysicalActualELiteral
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
local notation "PB" => Port (Fin 364) B
theorem fourZ_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(P:FourLowerPorts A)(j:Fin 4)(k:Fin (width j)):
 portMap f (fourStageZ d raw q P j k)=fourStageZ (f∘d) (f∘raw) (f q) (portFourMap f P) j k := by
 let X:=fun j=>(projectXY d raw q j (P.z j) (P.x j) false).1
 let Y:=fun j=>(projectXY d raw q j (P.z j) (P.y j) true).1
 let X':=fun j=>(projectXY (f∘d) (f∘raw) (f q) j (portMap f (P.z j)) (portMap f (P.x j)) false).1
 let Y':=fun j=>(projectXY (f∘d) (f∘raw) (f q) j (portMap f (P.z j)) (portMap f (P.y j)) true).1
 have hx:∀j,portMap f (X j)=X' j:=fun j=>projectXY_map f d raw q j _ _ false
 have hy:∀j,portMap f (Y j)=Y' j:=fun j=>projectXY_map f d raw q j _ _ true
 fin_cases j
 · fin_cases k
   · change portMap f (pMul (pConst 32) (X 0))=pMul (pConst 32) (X' 0)
     rw [mul_map,const_map,map_ofNat,hx]
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
 · fin_cases k
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · change portMap f (pMul (pConst (-8)) (X 1))=pMul (pConst (-8)) (X' 1)
     rw [mul_map,const_map,map_neg,map_ofNat,hx]
 · have hb:portMap f (x2Inv d raw q (X 2)).1=(x2Inv (f∘d) (f∘raw) (f q) (X' 2)).1 := by
     simp [x2Inv,invFixed,inv1,hx]
   fin_cases k
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · change portMap f (pMul (pMul (pConst 8) (x2Inv d raw q (X 2)).1) (Y 2))=_
     rw [mul_map,mul_map,const_map,map_ofNat,hb,hy];rfl
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · exact hb
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
 · have hb:portMap f (y3Inv d raw q (Y 3)).1=(y3Inv (f∘d) (f∘raw) (f q) (Y' 3)).1 := by
     simp [y3Inv,invFixed,inv1,add_map,const_map,hy,map_ofNat]
   have ha:portMap f (f3Inv d raw q (Y 3)).1=(f3Inv (f∘d) (f∘raw) (f q) (Y' 3)).1 := by
     simp [f3Inv,invFixed,inv1,f3Value,add_map,neg_map,mul_map,const_map,hb,map_ofNat]
   fin_cases k
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · change portMap f (pMul (pMul (pMul (pConst (-2)) (X 3)) (y3Inv d raw q (Y 3)).1) (f3Inv d raw q (Y 3)).1)=_
     rw [mul_map,mul_map,mul_map,const_map,map_neg,map_ofNat,hx,hb,ha];rfl
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
#print axioms fourZ_map
end AtlasD6FourZMap