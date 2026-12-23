import D6CleanBasisMap
namespace AtlasD6VmatMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap AtlasD6BasisMap D6FormalActualPorts D6LiteralTapes D6Tag1PhysicalVmat D6PhysicalActualELiteral D6Tag1ActualUpperPorts D6ActualVmat Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma shifted_map (f:A→+*B){n:Nat}(a:Nat)(z:Fin n→PA)(k:Fin (a+n)):
 portMap f (shiftedTape a z k)=shiftedTape a (portMap f∘z) k := by
 unfold shiftedTape
 split <;> simp [const_map,Function.comp_def]
lemma mono_map (f:A→+*B)(d:Fin 364→A){n:Nat}(D:Fin (n+1)→PA)(z:Fin n→PA)(a:Nat)(b:Fin 3)(k:Fin n):
 portMap f (monoTape d D z a b k)=monoTape (f∘d) (portMap f∘D) (portMap f∘z) a b k := by
 let dT:=padded (List.ofFn D)
 let eT:=padded (List.ofFn (portMap f∘D))
 have hD:portMap f∘dT=eT:=by funext j; simp only [dT,eT,Function.comp_apply,padded_map,List.map_ofFn]
 have hs:∀{m:Nat}(v:Fin m→PA),portMap f∘shiftedTape a v=shiftedTape a (portMap f∘v):=by intro m v;funext j;exact shifted_map f a v j
 have hS:∀{m:Nat}(v:Fin m→PA),portMap f (initialRemainder d n dT (List.ofFn v) k)=initialRemainder (f∘d) n eT (List.ofFn (portMap f∘v)) k:=by intro m v; rw [initial_map,hD,List.map_ofFn]
 fin_cases b
 · change portMap f (initialRemainder d n dT (List.ofFn (shiftedTape a (fun _:Fin 1=>pConst 1))) k)=_
   rw [hS,hs]
   have he:portMap (I:=Fin 364) f∘(fun _:Fin 1=>pConst (1:A))=(fun _:Fin 1=>pConst (1:B)):=by funext j;simp [Function.comp_apply,const_map]
   rw [he];rfl
 · change portMap f (initialRemainder d n dT (List.ofFn (shiftedTape a z)) k)=_
   rw [hS,hs];rfl
 · let zz:=initialRemainder d n dT (List.ofFn (mt d z z))
   let zz':=initialRemainder (f∘d) n eT (List.ofFn (mt (f∘d) (portMap f∘z) (portMap f∘z)))
   have hM:portMap f∘mt d z z=mt (f∘d) (portMap f∘z) (portMap f∘z):=by funext j;exact mulTape_map f d z z j.val
   have hz:portMap f∘zz=zz':=by
     funext j
     change portMap f (initialRemainder d n dT (List.ofFn (mt d z z)) j)=_
     rw [initial_map,hD,List.map_ofFn,hM]
   change portMap f (initialRemainder d n dT (List.ofFn (shiftedTape a zz)) k)=_
   rw [hS,hs,hz];rfl
lemma Vmat_map (f:A→+*B)(d:Fin 364→A)
 (D:(j:Fin 4)→Fin (width j+1)→PA)(z:(j:Fin 4)→Fin (width j)→PA):
 (physicalVmat d D z).map (portMap f)=physicalVmat (f∘d) (fun j=>portMap f∘D j) (fun j=>portMap f∘z j) := by
 ext i k
 change portMap f (physicalVmat d D z i k)=_
 unfold physicalVmat
 exact mono_map f d _ _ _ _ _
#print axioms Vmat_map
end AtlasD6VmatMap