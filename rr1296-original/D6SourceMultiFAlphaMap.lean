import D6SourceMultiTapeMap
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6PortOpsMap D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts
variable {I A B:Type*}[Fintype I][DecidableEq I][CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port I A
theorem sourceCubeErr_map (f:A→+*B)(d:I→A)(q:A)(Y W:Fin 9→PA):
 portMap f∘sourceCubeErr d q Y W=sourceCubeErr (f∘d) (f q) (portMap f∘Y) (portMap f∘W):=by
 change portMap f∘crtMul d W _ = crtMul (f∘d) (portMap f∘W) _
 rw [crtMul_map,crtAdd_map,crtAdd_map,crtScale_map,crtScale_map,crtScale_map,crtMul_map,crtMul_map,crtMul_map]
 simp only [mul_map,const_map,map_ofNat]
theorem sourceEf_map (f:A→+*B)(d:I→A)(q:A)(D:Fin 10→PA)(Y W E:Fin 9→PA):
 portMap f∘sourceEf d q D Y W E=sourceEf (f∘d) (f q) (portMap f∘D) (portMap f∘Y) (portMap f∘W) (portMap f∘E):=by
 funext k
 simp only [Function.comp_apply,sourceEf,sourceWindowRem_map]
 congr 1
 · funext j;exact crtPad_map f D j
 · funext j
   change portMap f (padded (List.ofFn (crtAdd d E (sourceCubeErr d q Y W))) j)=_
   rw [crtPad_map,crtAdd_map,sourceCubeErr_map]
theorem sourceAlpha_map (f:A→+*B)(d:I→A)(q:A)(D:Fin 10→PA)(P:Fin 33→PA)(T:Fin 9→PA):
 portMap f∘sourceAlpha d q D P T=sourceAlpha (f∘d) (f q) (portMap f∘D) (portMap f∘P) (portMap f∘T):=by
 funext k
 by_cases h:k.val<9
 · simp only [Function.comp_apply,sourceAlpha,h,dif_pos,pSub,add_map,neg_map,mul_map,const_map,sourceWindowRem_map]
   have hD:portMap f∘padded (List.ofFn D)=padded (List.ofFn (portMap f∘D)):=funext (crtPad_map f D)
   have hP:portMap f∘padded (List.ofFn P)=padded (List.ofFn (portMap f∘P)):=funext (crtPad_map f P)
   rw [hD,hP]
 · simp [Function.comp_apply,sourceAlpha,h]
theorem sourceF_map (f:A→+*B)(d:I→A)(G:Fin 12→PA)(Pe:Fin 7→PA):
 portMap f∘sourceF d G Pe=sourceF (f∘d) (portMap f∘G) (portMap f∘Pe):=by
 change portMap f∘crtAdd d (crtMul d G (crtMul d G G)) _ = crtAdd (f∘d) (crtMul (f∘d) (portMap f∘G) (crtMul (f∘d) (portMap f∘G) (portMap f∘G))) _
 rw [crtAdd_map,crtMul_map,crtMul_map]
 congr 1
 funext k
 simp [Function.comp_apply,neg_map]
#print axioms sourceEf_map
#print axioms sourceAlpha_map
#print axioms sourceF_map
end AtlasD6SourceMultiCRT
