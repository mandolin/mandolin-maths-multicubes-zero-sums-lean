import D6CleanFourMap
namespace AtlasD6H0Map
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap D6FormalActualPorts D6Tag1KxLiteralTrace D6PhysicalH0Exact
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma low_map (f:A→+*B)(d:Fin 364→A)(u:PA)(a:Cub):
 portMap f (lowPort d u a)=lowPort (f∘d) (portMap f u) a := by
 unfold lowPort portMap
 congr 1
 unfold lowNumerator
 have hm (i:Nat):f (flat d (pPow u i) (exponent u a.denLow))=flat (f∘d) (pPow (portMap f u) i) (exponent (portMap f u) a.denLow) := by
   rw [flat_map,pow_map];rfl
 simp only [map_add]
 split_ifs <;> simp [hm] <;> rfl
lemma err_map (f:A→+*B)(u:PA)(j:Nat):portMap f (errZero u j)=errZero (portMap f u) j := by simp [errZero,portMap] <;> rfl
lemma val_map (f:A→+*B)(d:Fin 364→A)(u:PA)(q:A)(a:Kx):
 portMap f (physicalVal d u q a)=physicalVal (f∘d) (portMap f u) (f q) a := by
 simp [physicalVal,add_map,mul_map,const_map,low_map,err_map]
lemma H0_map (f:A→+*B)(d:Fin 364→A)(u:PA)(q:A)(i:Fin 7):
 portMap f (actualH0 d u q i)=actualH0 (f∘d) (portMap f u) (f q) i :=
 val_map f d u q _
lemma startup_u_map (f:A→+*B)(d raw:Fin 364→A)(q b bU:A):
 portMap f (actual_u_from_lower d raw q b bU)=actual_u_from_lower (f∘d) (f∘raw) (f q) (f b) (f bU) := by
 unfold actual_u_from_lower fixedLead137
 simp [fixedCenterU,fixedCenterI,center1,mul_map,const_map,inv1]
lemma startup_i_map (f:A→+*B)(d raw:Fin 364→A)(q b bI:A):
 portMap f (actual_i_from_lower d raw q b bI)=actual_i_from_lower (f∘d) (f∘raw) (f q) (f b) (f bI) := by
 unfold actual_i_from_lower fixedLead137
 simp [fixedCenterI,center1,mul_map,const_map,inv1]
#print axioms H0_map
#print axioms startup_u_map
end AtlasD6H0Map