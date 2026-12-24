import D6CleanStageMap
namespace AtlasD6FourVMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6FourZMap AtlasD6LateYMap AtlasD6StageMap D6FormalActualPorts D6Tag1ActualProjective D6PhysicalMovingInputs D6ActualMovingRest D6ActualMovingTwo D6Tag1ActualUpperPorts D6ActualVmat D6ActualProjectedTagOne D6PhysicalActualELiteral
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma pErr_map (f:A→+*B)(d:Fin 364→A)(x w q:PA):
 portMap f (pErr d x w q)=pErr (f∘d) (portMap f x) (portMap f w) (portMap f q):=by
 simp [pErr,add_map,mul_map,pow_map,const_map,map_ofNat]
lemma projectionE_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(j:Fin 4)(x y z e:PA):
 portMap f (projective d raw q j x y z e).2.2=(projective (f∘d) (f∘raw) (f q) j (portMap f x) (portMap f y) (portMap f z) (portMap f e)).2.2:=by
 unfold projective projInv xyStart zInput projectXY
 simp [add_map,mul_map,neg_map,pow_map,const_map,center1,center2,inv1,inv2,pErr_map,map_natCast,projInv,xyStart,zInput]
lemma v0_map (f:A→+*B)(E:PA):portMap f (v0 E)=v0 (portMap f E):=by simp [v0,mul_map,const_map,map_ofNat]
lemma v1_map (f:A→+*B)(d:Fin 364→A)(q:A)(b t E:PA):portMap f (v1 d q b t E)=v1 (f∘d) (f q) (portMap f b) (portMap f t) (portMap f E):=by
 simp [v1,mul_map,add_map,const_map,map_ofNat,map_neg]
lemma v3_map (f:A→+*B)(d:Fin 364→A)(q:A)(b t E g a h:PA):
 portMap f (v3 d q b t E g a h)=v3 (f∘d) (f q) (portMap f b) (portMap f t) (portMap f E) (portMap f g) (portMap f a) (portMap f h):=by
 simp [v3,mul_map,add_map,const_map,map_ofNat,map_neg,neg_map,pErr_map,pow_map]
lemma poleF_map (f:A→+*B):portMap f∘(poleF:Fin 7→PA)=(poleF:Fin 7→Port (Fin 364) B):=by
 funext j;fin_cases j <;> simp [poleF,Function.comp_apply,const_map,map_ofNat,map_neg]
lemma vTape_map (f:A→+*B)(d:Fin 364→A)(q:A)(b t E:PA):
 portMap f∘vTape d q b t E=vTape (f∘d) (f q) (portMap f b) (portMap f t) (portMap f E):=by
 funext j;change portMap f (vTape d q b t E j)=_
 unfold vTape
 rw [add_map,mul_map,neg_map,mul_map,mul_map,pow_map,pErr_map,const_map,const_map,map_one]
 exact congrArg₂ (pAdd (f∘d)) (congrArg (fun p=>pMul p _) (congrFun (pole_map f) j)) (congrArg (fun p=>pNeg (pMul p _)) (congrFun (poleF_map f) j))
theorem fourV_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(P:FourLowerPorts A)(j:Fin 4)(k:Fin (width j)):
 portMap f (fourStageV d raw q P j k)=fourStageV (f∘d) (f∘raw) (f q) (portFourMap f P) j k := by
 let X:=fun j=>(projectXY d raw q j (P.z j) (P.x j) false).1
 let Y:=fun j=>(projectXY d raw q j (P.z j) (P.y j) true).1
 let E:=fun j=>(projective d raw q j (P.x j) (P.y j) (P.z j) (P.E j)).2.2
 let X':=fun j=>(projectXY (f∘d) (f∘raw) (f q) j (portMap f (P.z j)) (portMap f (P.x j)) false).1
 let Y':=fun j=>(projectXY (f∘d) (f∘raw) (f q) j (portMap f (P.z j)) (portMap f (P.y j)) true).1
 let E':=fun j=>(projective (f∘d) (f∘raw) (f q) j (portMap f (P.x j)) (portMap f (P.y j)) (portMap f (P.z j)) (portMap f (P.E j))).2.2
 have hx:∀j,portMap f (X j)=X' j:=fun j=>projectXY_map f d raw q j _ _ false
 have hy:∀j,portMap f (Y j)=Y' j:=fun j=>projectXY_map f d raw q j _ _ true
 have he:∀j,portMap f (E j)=E' j:=fun j=>projectionE_map f d raw q j _ _ _ _
 fin_cases j
 · fin_cases k
   · change portMap f (v0 (E 0))=v0 (E' 0);rw [v0_map,he]
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
 · let t:=y1Inv d raw q (Y 1)
   let t':=y1Inv (f∘d) (f∘raw) (f q) (Y' 1)
   have ht1:portMap f t.1=t'.1:=by simp [t,t',y1Inv,invFixed,inv1,hy]
   have ht2:portMap f t.2=t'.2:=by simp [t,t',y1Inv,invFixed,inv2,hy]
   fin_cases k
   · change portMap f (v1 d q t.1 t.2 (E 1))=v1 (f∘d) (f q) t'.1 t'.2 (E' 1);rw [v1_map,ht1,ht2,he]
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
 · let t:=x2Inv d raw q (X 2)
   let t':=x2Inv (f∘d) (f∘raw) (f q) (X' 2)
   have ht1:portMap f t.1=t'.1:=by simp [t,t',x2Inv,invFixed,inv1,hx]
   have ht2:portMap f t.2=t'.2:=by simp [t,t',x2Inv,invFixed,inv2,hx]
   change Fin 6 at k
   change portMap f (initialRemainder d 6 (padded (List.ofFn (dt2 (Y 2)))) (List.ofFn (vTape d q t.1 t.2 (E 2))) k)=_
   rw [initial_map,List.map_ofFn,vTape_map,ht1,ht2,he,pad_map]
   have hd:portMap f∘dt2 (Y 2)=dt2 (Y' 2):=by
     funext i
     exact fourD_map f d raw q P 2 i
   rw [hd];rfl
 · let t:=y3Inv d raw q (Y 3)
   let t':=y3Inv (f∘d) (f∘raw) (f q) (Y' 3)
   let a:=f3Inv d raw q (Y 3)
   let a':=f3Inv (f∘d) (f∘raw) (f q) (Y' 3)
   have ht1:portMap f t.1=t'.1:=by simp [t,t',y3Inv,invFixed,inv1,hy,add_map,const_map,map_ofNat]
   have ht2:portMap f t.2=t'.2:=by simp [t,t',y3Inv,invFixed,inv2,hy,add_map,const_map,map_ofNat]
   have hf:portMap f (f3Value d raw q (Y 3))=f3Value (f∘d) (f∘raw) (f q) (Y' 3):=by simp [f3Value,add_map,neg_map,mul_map,const_map,hy,ht1,t,t',y3Inv,invFixed,inv1,map_ofNat]
   have ha1:portMap f a.1=a'.1:=by simp [a,a',f3Inv,invFixed,inv1,hf]
   have ha2:portMap f a.2=a'.2:=by simp [a,a',f3Inv,invFixed,inv2,hf]
   fin_cases k
   · change portMap f (v3 d q t.1 t.2 (E 3) (f3Value d raw q (Y 3)) a.1 a.2)=_
     rw [v3_map,ht1,ht2,he,hf,ha1,ha2];rfl
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
   · exact (const_map f (0:A)).trans (congrArg pConst (map_zero f))
#print axioms fourV_map
end AtlasD6FourVMap
