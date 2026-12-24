import D6SourceMultiTerminalMap
import D6SourceMultiMatrixFold
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SourceExactAudit AtlasD6MultiUpper D6FormalActualPorts D6Tag1ActualUpperPorts Matrix
variable {I A B:Type*}[Fintype I][DecidableEq I][CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port I A
lemma genericMAdapt_map (f:A→+*B)(d:I→A)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA){n:Nat}(hn:n=33):
 (genericMAdapt d D F Ef v e n hn).map (portMap f)=genericMAdapt (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e) n hn:=by
 ext i j
 exact congrFun (congrFun (genericM_map f d D F Ef v e) (Fin.cast hn i)) (Fin.cast hn j)
lemma actualPortProduct_map_aux (f:A→+*B)(p:PA)(l:List PA):
 portMap f (l.foldl pMul p)=(l.map (portMap f)).foldl pMul (portMap f p):=by
 induction l generalizing p with
 | nil=>rfl
 | cons a l ih=>simp only [List.foldl_cons,List.map_cons,ih,mul_map]
lemma actualPortProduct_map (f:A→+*B)(l:List PA):
 portMap f (actualPortProduct l)=actualPortProduct (l.map (portMap f)):=by
 unfold actualPortProduct
 rw [actualPortProduct_map_aux,const_map,map_one]
lemma genericSignPort_map (f:A→+*B)(sg:Bool):
 portMap f (genericSignPort sg:PA)=genericSignPort sg:=by cases sg <;> simp [genericSignPort,const_map]
theorem actualMultiScale_map (f:A→+*B){m:Nat}(q:Fin m→PA)(sg:Fin m→Bool)(wt:Fin m→Nat):
 portMap f (actualMultiScale q sg wt)=actualMultiScale (portMap f∘q) sg wt:=by
 unfold actualMultiScale
 rw [actualPortProduct_map,List.map_ofFn]
 congr 1
 apply congrArg List.ofFn
 funext i
 simp [Function.comp_apply,genericPowMap,mul_map,genericSignPort_map]
def actualMultiPhysicalMap {m:Nat}(f:A→+*B)(o:ActualMultiPhysical I A m):ActualMultiPhysical I B m:=
 ⟨portMap f∘o.N,portMap f o.H,portMap f o.S,portMap f o.Z,portMap f o.E⟩
theorem actualMultiUpperTape_map (f:A→+*B)(eps:A){m:Nat}(sg:Fin m→Bool)(wt:Fin m→Nat)
 (d:I→A)(rawPhi:Fin 33→A)(q:Fin m→PA)(D:Fin m→Fin 10→PA)(F:Fin 34→PA)(Ef:Fin m→Fin 9→PA)
 (α:Fin m→Fin 33→PA)(e:Fin m→Fin 9→PA)(g:Fin 12→PA){n:Nat}(hn:n=33):
 actualMultiPhysicalMap f (actualMultiUpperTape eps sg wt d rawPhi q D F Ef α e g hn)=
 actualMultiUpperTape (f eps) sg wt (f∘d) (f∘rawPhi) (portMap f∘q) (fun i=>portMap f∘D i) (portMap f∘F)
 (fun i=>portMap f∘Ef i) (fun i=>portMap f∘α i) (fun i=>portMap f∘e i) (portMap f∘g) hn:=by
 let Mi:=fun i=>genericMAdapt d (D i) F (Ef i) (α i) (e i) n hn
 let Mi':=fun i=>genericMAdapt (f∘d) (portMap f∘D i) (portMap f∘F) (portMap f∘Ef i) (portMap f∘α i) (portMap f∘e i) n hn
 let M:=sourceOrderedProduct d (repeatSlots Mi wt)
 let M':=sourceOrderedProduct (f∘d) (repeatSlots Mi' wt)
 let p:Fin n→PA:=fun i=>pConst (rawPhi (Fin.cast hn i))
 let p':Fin n→Port I B:=fun i=>pConst (f (rawPhi (Fin.cast hn i)))
 have hm:M.map (portMap f)=M':=by
   unfold M M'
   rw [sourceOrderedProduct_map,repeatSlots_map]
   congr 1
   congr 1
   funext i
   exact genericMAdapt_map f d (D i) F (Ef i) (α i) (e i) hn
 have hp:portMap f∘p=p':=by funext i;exact const_map f _
 let o:=multiHsw eps d hn M p g
 let o':=multiHsw (f eps) (f∘d) hn M' p' (portMap f∘g)
 have ho:(portMap f o.1,portMap f o.2.1,portMap f o.2.2)=o':=by
   unfold o o';rw [multiHsw_map,hm,hp]
 have hh:portMap f o.1=o'.1:=congrArg Prod.fst ho
 have hs:portMap f o.2.1=o'.2.1:=congrArg (fun a=>a.2.1) ho
 have hw:portMap f o.2.2=o'.2.2:=congrArg (fun a=>a.2.2) ho
 have hk3:portMap f (genericRawK d F hn M p g 2)=genericRawK (f∘d) (portMap f∘F) hn M' p' (portMap f∘g) 2:=by rw [genericRawK_map,hm,hp]
 have hk6:portMap f (genericRawK d F hn M p (multiXBank eps) 5)=genericRawK (f∘d) (portMap f∘F) hn M' p' (multiXBank (f eps)) 5:=by rw [genericRawK_map,hm,hp,multiXBank_map]
 unfold actualMultiPhysicalMap actualMultiUpperTape
 have hfield (N N':Fin m→Port I B)(H S Z E H' S' Z' E':Port I B)(hN:N=N')(hH:H=H')(hS:S=S')(hZ:Z=Z')(hE:E=E'):
    ActualMultiPhysical.mk N H S Z E=ActualMultiPhysical.mk N' H' S' Z' E':=by simp [hN,hH,hS,hZ,hE]
 apply hfield
 · funext i
   simp [Function.comp_apply,mul_map,genericSignPort_map,genericSlotN_map]
 · exact hh
 · exact hs
 · rw [genericZ_map]
   exact congrArg₂ literalZ hh hw
 · change portMap f (pMul (pSub d (pMul (pMul (pConst 108) (sourcePow o.1 3)) (genericRawK d F hn M p g 2))
      (genericRawK d F hn M p (multiXBank eps) 5)) (actualMultiScale q sg wt))=
    pMul (pSub (f∘d) (pMul (pMul (pConst 108) (sourcePow o'.1 3)) (genericRawK (f∘d) (portMap f∘F) hn M' p' (portMap f∘g) 2))
      (genericRawK (f∘d) (portMap f∘F) hn M' p' (multiXBank (f eps)) 5)) (actualMultiScale (portMap f∘q) sg wt)
   simp only [genericPSub_map,mul_map,const_map,map_ofNat,genericPowMap,actualMultiScale_map,hh,hk3,hk6]
#print axioms actualMultiUpperTape_map
end AtlasD6SourceMultiCRT
