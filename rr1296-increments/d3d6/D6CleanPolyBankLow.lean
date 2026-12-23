import D6CleanPolyPoints364
namespace AtlasD6PolyBankLow
open AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualLowerBank AtlasD6ActualLowerSession AtlasD6ActualStartupSession AtlasD6ActualLowerProduct AtlasD6PortMap D6FormalActualPorts D6Tag1ActualProjective D6PhysicalMovingInputs MvPolynomial
variable {A B:Type*}[CommRing A][CommRing B]
lemma early_map (f:A→+*B)(base raw:Fin 364→A)(q:A)(z:Fin 4→A):
 f∘early base raw q z=early (f∘base) (f∘raw) (f q) (f∘z) := by
 funext i
 unfold early Function.comp
 split_ifs <;> simp [*,map_ofNat]
lemma pn_map (f:A→+*B)(d raw:Fin 364→A)(q x:A)(j:Fin 4)(isy:Bool):
 f (pn d raw q x j isy)=pn (f∘d) (f∘raw) (f q) (f x) j isy := by simp [pn]
lemma a171_map (f:A→+*B)(d raw:Fin 364→A)(q y:A):
 f (a171 d raw q y)=a171 (f∘d) (f∘raw) (f q) (f y) := by simp [a171,pn_map,map_ofNat]
lemma lower_map (f:A→+*B)(base raw:Fin 364→A)(q:A)(x y z:Fin 4→A):
 f∘lower base raw q x y z=lower (f∘base) (f∘raw) (f q) (f∘x) (f∘y) (f∘z) := by
 funext i
 have he : ∀k,f (early base raw q z k)=early (f∘base) (f∘raw) (f q) (f∘z) k := fun k=>congrFun (early_map f base raw q z) k
 unfold lower
 simp only [Function.comp_apply]
 split_ifs <;> simp [*,pn_map,a171_map,early_map,map_ofNat]
noncomputable section
def b137P (base:Fin 364→PP)(i:Fin 364):PP:=if i=137 then rawP 137*pB364+rawP 138*pQ364 else if i=139 then rawP 139+rawP 140*pQ364 else base i
def b181P (base:Fin 364→PP)(i:Fin 364):PP:=if i=181 then rawP 181+rawP 182*pQ364 else base i
def dbankP (base:Fin 364→PP):Fin 364→PP:=
 lower (b181P (b137P base)) rawP pQ364 (fun j=>(pointsP.x j).num) (fun j=>(pointsP.y j).num) (fun j=>(pointsP.z j).num)
lemma eval_b137 (v:Fin 364→ℤ)(base:Fin 364→PP):ev v∘b137P base=base137 (ev v∘base) v := by
 funext i
 simp only [b137P,base137,Function.comp_apply]
 split_ifs <;> simp [evalb,evalq,show ∀i,ev v (rawP i)=rawQ v i from congrFun (evalRaw v)]
lemma eval_b181 (v:Fin 364→ℤ)(base:Fin 364→PP):ev v∘b181P base=base181 (ev v∘base) v := by
 funext i
 simp only [b181P,base181,Function.comp_apply]
 split_ifs <;> simp [evalq,show ∀i,ev v (rawP i)=rawQ v i from congrFun (evalRaw v)]
theorem evalDbank (v:Fin 364→ℤ)(base:Fin 364→PP):ev v∘dbankP base=dbank (ev v∘base) v := by
 unfold dbankP dbank bank181 AtlasD6ActualLowerSession.bank
 rw [lower_map,eval_b181,eval_b137,evalRaw,evalq]
 have hx:ev v∘(fun j=>(pointsP.x j).num)=fun j=>((P v).x j).num:=funext (fun j=>congrArg Port.num ((evalPoints v).1 j))
 have hy:ev v∘(fun j=>(pointsP.y j).num)=fun j=>((P v).y j).num:=funext (fun j=>congrArg Port.num ((evalPoints v).2.1 j))
 have hz:ev v∘(fun j=>(pointsP.z j).num)=fun j=>((P v).z j).num:=funext (fun j=>congrArg Port.num ((evalPoints v).2.2.1 j))
 rw [hx,hy,hz]
#print axioms evalDbank
end
end AtlasD6PolyBankLow