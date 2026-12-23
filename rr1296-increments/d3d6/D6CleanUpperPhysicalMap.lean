import D6CleanUpperTerminalMap
import D6CleanActualLatePoly
namespace AtlasD6UpperPhysicalMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6UpperBankMap AtlasD6UpperRowMap AtlasD6UpperObsMap AtlasD6UpperTerminalMap D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
def upperMap (f:A→+*B)(o:PhysicalUpper A):PhysicalUpper B:=⟨portMap f o.N,portMap f o.H,portMap f o.S,portMap f o.Z,portMap f o.E⟩
lemma tag1MAdapt_map (f:A→+*B)(d:Fin 364→A)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA){n:Nat}(hn:n=33):
 (tag1MAdapt d D F Ef v e n hn).map (portMap f)=tag1MAdapt (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e) n hn := by
 ext i j;exact congrFun (congrFun (tag1M_map f d D F Ef v e) (Fin.cast hn i)) (Fin.cast hn j)
lemma physicalUpper_map (f:A→+*B)(d raw:Fin 364→A)(q:PA)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA)(g:Fin 12→PA):
 upperMap f (physicalUpperTape d raw q D F Ef v e g (n:=33) rfl)=physicalUpperTape (f∘d) (f∘raw) (portMap f q) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e) (portMap f∘g) (n:=33) rfl:=by
 let M:=tag1MAdapt d D F Ef v e 33 rfl
 let M':=tag1MAdapt (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e) 33 rfl
 let p:=fun i:Fin 33=>phiBank raw (Fin.cast rfl i)
 let p':=fun i:Fin 33=>phiBank (f∘raw) (Fin.cast rfl i)
 have hm:M.map (portMap f)=M':=tag1MAdapt_map f d D F Ef v e rfl
 have hp:portMap f∘p=p':=by funext j;exact congrFun (phi_map f raw) j
 let o:=literalHsw d raw rfl M g
 let o':=literalHsw (f∘d) (f∘raw) rfl M' (portMap f∘g)
 have ho:(portMap f o.1,portMap f o.2.1,portMap f o.2.2)=o':=by
   unfold o o';rw [Hsw_map,hm]
 have hh:portMap f o.1=o'.1:=congrArg Prod.fst ho
 have hs:portMap f o.2.1=o'.2.1:=congrArg (fun x=>x.2.1) ho
 have hw:portMap f o.2.2=o'.2.2:=congrArg (fun x=>x.2.2) ho
 have hk3:portMap f (literalRawK d F rfl M p g 2)=literalRawK (f∘d) (portMap f∘F) rfl M' p' (portMap f∘g) 2:=by rw [literalRawK_map,hm,hp]
 have hk6:portMap f (literalRawK d F rfl M p sourceXBank 5)=literalRawK (f∘d) (portMap f∘F) rfl M' p' sourceXBank 5:=by rw [literalRawK_map,hm,hp,sourceX_map]
 unfold physicalUpperTape upperMap
 simp only [slotN_map,literalZ_map,literalE_map]
 have hfield (N H S Z E N' H' S' Z' E':Port (Fin 364) B)(hN:N=N')(hH:H=H')(hS:S=S')(hZ:Z=Z')(hE:E=E'):PhysicalUpper.mk N H S Z E=PhysicalUpper.mk N' H' S' Z' E':=by simp [hN,hH,hS,hZ,hE]
 apply hfield
 · rfl
 · exact hh
 · exact hs
 · exact congrArg₂ literalZ hh hw
 · rw [hk3,hk6,hh]
#print axioms physicalUpper_map
end AtlasD6UpperPhysicalMap