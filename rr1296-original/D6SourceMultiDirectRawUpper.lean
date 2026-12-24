import D6SourceMultiUpperTransport
import D6SourceMultiWMap
import D6SourceMultiFAlphaMap
import D6SourceMultiCommonUpperClear
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6FinalNormalMap D6FormalActualPorts D6Tag1ActualCRT Polynomial
variable {I A B K:Type*}[Fintype I][DecidableEq I][CommRing A][CommRing B][Nontrivial A][Nontrivial B][Field K][CharZero K]
local notation "PA" => Port I A
noncomputable def actualCommonUpperDirect (eps:A){m:Nat}(sg:Fin m→Bool)(wt:Fin m→Nat)
 (d:I→A)(rawPhi:Fin 33→A)(q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)
 (D:Fin m→Fin 10→PA)(Y E:Fin m→Fin 9→PA)(raw:Fin 11→A)(tail:Fin 9→PA)(P:Fin 7→PA)(α0:Fin m→Fin 33→PA)(aTail:Fin m→Fin 9→PA):ActualMultiPhysical I A m:=
 let G:=actualCommonG d q j η ξ D Y (crtG0 raw) tail
 let W:=actualCommonW d q j η ξ D Y (crtG0 raw) tail
 let F:=sourceF d G P
 let Ef:=fun i=>sourceEf d (q i) (D i) (Y i) (W i) (E i)
 let α:=fun i=>sourceAlpha d (q i) (D i) (α0 i) (aTail i)
 actualMultiUpperTape eps sg wt d rawPhi (fun i=>pConst (q i)) D F Ef α aTail G (n:=33) rfl
theorem actualMultiUpperTape_fixed (eps:A){m:Nat}(sg:Fin m→Bool)(wt:Fin m→Nat)
 (d:I→A)(rawPhi:Fin 33→A)(q:Fin m→PA)(D:Fin m→Fin 10→PA)(F:Fin 34→PA)(Ef:Fin m→Fin 9→PA)
 (α:Fin m→Fin 33→PA)(e:Fin m→Fin 9→PA)(g:Fin 12→PA){n:Nat}(hn:n=33):
 actualMultiUpperTape eps sg wt d rawPhi q D F Ef α e g hn=actualMultiUpperTape eps sg wt d rawPhi q D F Ef α e g (n:=33) rfl:=by subst n;rfl
theorem actualCommonUpperDirect_eq (eps:A){m:Nat}(sg:Fin m→Bool)(wt:Fin m→Nat)(φ:A→+*K)(d:I→A)(rawPhi:Fin 33→A)(hd:∀j,φ (d j)≠0)
 (q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)(D:Fin m→Fin 10→PA)(Y E:Fin m→Fin 9→PA)
 (raw:Fin 11→A)(tail:Fin 9→PA)(P:Fin 7→PA)(α0:Fin m→Fin 33→PA)(aTail:Fin m→Fin 9→PA)
 (hp:crtTapePoly φ d P=GammaActualUpperPE.Pe (φ eps)):
 actualCommonUpper eps sg wt φ d rawPhi hd q j η ξ D Y E raw tail P α0 aTail hp=
 actualCommonUpperDirect eps sg wt d rawPhi q j η ξ D Y E raw tail P α0 aTail:=by
 unfold actualCommonUpper actualCommonUpperDirect
 rw [actualMultiUpperTape_fixed]
theorem actualCommonUpperDirect_map (f:A→+*B)(eps:A){m:Nat}(sg:Fin m→Bool)(wt:Fin m→Nat)
 (d:I→A)(rawPhi:Fin 33→A)(q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)
 (D:Fin m→Fin 10→PA)(Y E:Fin m→Fin 9→PA)(raw:Fin 11→A)(tail:Fin 9→PA)(P:Fin 7→PA)(α0:Fin m→Fin 33→PA)(aTail:Fin m→Fin 9→PA):
 actualMultiPhysicalMap f (actualCommonUpperDirect eps sg wt d rawPhi q j η ξ D Y E raw tail P α0 aTail)=
 actualCommonUpperDirect (f eps) sg wt (f∘d) (f∘rawPhi) (f∘q) j (f∘η) (f∘ξ)
 (fun i=>portMap f∘D i) (fun i=>portMap f∘Y i) (fun i=>portMap f∘E i) (f∘raw) (portMap f∘tail) (portMap f∘P)
 (fun i=>portMap f∘α0 i) (fun i=>portMap f∘aTail i):=by
 unfold actualCommonUpperDirect
 rw [actualMultiUpperTape_map,sourceF_map,actualCommonG_map,crtG0_map]
 congr 1
 · funext i
   rw [sourceEf_map,actualCommonW_map,crtG0_map]
   rfl
 · funext i
   exact sourceAlpha_map f d (q i) (D i) (α0 i) (aTail i)
def actualMultiOut (d:I→A)(raw:Fin 4→A){m:Nat}(wt:Fin m→Nat)(o:ActualMultiPhysical I A m):A×A×A×A×A:=
 actualNormalize raw (GammaActualRawAST.clearData d (fun i=>multiReadUnaltered (o.N i)) wt
   (multiReadUnaltered o.H) (multiReadUnaltered o.S) (multiReadUnaltered o.Z) (multiReadUnaltered o.E))
lemma actualNormalize_map (f:A→+*B)(raw:Fin 4→A)(o:A×A×A×A×A):
 tupleMap f (actualNormalize raw o)=actualNormalize (f∘raw) (tupleMap f o):=by
 simp [tupleMap,actualNormalize,err,sextErr,cbErr,map_ofNat,Function.comp_apply]
theorem actualMultiOut_map (f:A→+*B)(d:I→A)(raw:Fin 4→A){m:Nat}(wt:Fin m→Nat)(o:ActualMultiPhysical I A m):
 tupleMap f (actualMultiOut d raw wt o)=actualMultiOut (f∘d) (f∘raw) wt (actualMultiPhysicalMap f o):=by
 unfold actualMultiOut
 rw [actualNormalize_map]
 unfold tupleMap
 rw [GammaActualRawAST.map_clearData]
 rfl
#print axioms actualCommonUpperDirect_eq
#print axioms actualCommonUpperDirect_map
#print axioms actualMultiOut_map
end AtlasD6SourceMultiCRT
