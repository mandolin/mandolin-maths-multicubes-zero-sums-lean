import D6WeightedClear
import D6CleanUpperPhysicalMap
set_option linter.all false
namespace AtlasD6WeightedUpperMap
open Matrix AtlasD6WeightedUpper AtlasD6PhaseUpper AtlasD6PortMap AtlasD6PortOpsMap AtlasD6UpperBankMap AtlasD6UpperRowMap AtlasD6UpperObsMap AtlasD6UpperTerminalMap AtlasD6UpperPhysicalMap AtlasD6LateDMap AtlasD6LateEMap AtlasD6SupportBankMap D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6PhysicalActualELiteral D6LiteralTapes D6LiteralAdjMV
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma phaseX_map (negate:Bool)(f:A→+*B):portMap f∘(phaseXBank negate:Fin 2→PA)=phaseXBank negate:=by
 funext j;fin_cases j <;> simp [phaseXBank,Function.comp_apply,phase_map,const_map,map_ofNat]
lemma phaseF_map (f:A→+*B)(d:Fin 364→A)(negate:Bool)(g:Fin 12→PA):
 portMap f∘phaseFbank d negate g=phaseFbank (f∘d) negate (portMap f∘g):=by
 have hs:portMap f∘sqBank d g=sqBank (f∘d) (portMap f∘g):=by funext j;exact mulTape_map f d g g j.val
 funext j;change portMap f (phaseFbank d negate g j)=_
 unfold phaseFbank cbBank
 rw [add_map,neg_map,mulTape_map,hs]
 have hp:=congrFun (bankTape_fn f (peTape negate)) j.val
 rw [peTape_map] at hp
 exact congrArg (fun t=>pAdd (f∘d) (mulTape (f∘d) (portMap f∘g) (sqBank (f∘d) (portMap f∘g)) j.val) (pNeg t)) hp
lemma portMatMul_map (f:A→+*B)(d:Fin 364→A){n:Nat}(M N:Matrix (Fin n) (Fin n) PA):
 (portMatMul d M N).map (portMap f)=portMatMul (f∘d) (M.map (portMap f)) (N.map (portMap f)):=by
 ext i j;change portMap f ((List.ofFn fun k:Fin n=>pMul (M i k) (N k j)).foldl (pAdd d) (pConst 0))=_
 rw [foldFn_map]
 congr 1
 apply congrArg List.ofFn
 funext k;exact mul_map f _ _
lemma portPowSucc_map (f:A→+*B)(d:Fin 364→A){n:Nat}(M:Matrix (Fin n) (Fin n) PA)(k:Nat):
 (portPowSucc d M k).map (portMap f)=portPowSucc (f∘d) (M.map (portMap f)) k:=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [portPowSucc,portMatMul_map,ih,portPowSucc]
lemma signPort_map (f:A→+*B)(sg:Bool):portMap f (signPort sg:PA)=signPort sg:=by cases sg <;> simp [signPort,const_map,map_neg]
lemma weightLiteralE_map (f:A→+*B)(d:Fin 364→A)(H K3 K6 q:PA)(sg:Bool)(k:Nat):
 portMap f (weightLiteralE d H K3 K6 q sg k)=weightLiteralE (f∘d) (portMap f H) (portMap f K3) (portMap f K6) (portMap f q) sg k:=by
 simp only [weightLiteralE,signedWeightScale,pSub_map,mul_map,const_map,map_ofNat,sourcePowMap,signPort_map]
lemma phaseHsw_map (negate:Bool)(f:A→+*B)(d raw:Fin 364→A){n:Nat}(hn:n=33)(M:Matrix (Fin n) (Fin n) PA)(g:Fin 12→PA):
 let o:=phaseHsw negate d raw hn M g
 (portMap f o.1,portMap f o.2.1,portMap f o.2.2)=phaseHsw negate (f∘d) (f∘raw) hn (M.map (portMap f)) (portMap f∘g):=by
 subst n
 unfold phaseHsw
 have hp:(portMap f∘(fun i:Fin 33=>phiBank raw (Fin.cast rfl i)))=(fun i:Fin 33=>phiBank (f∘raw) (Fin.cast rfl i)):=by funext j;exact congrFun (phi_map f raw) j
 have h:=upperAdj_map f d M (fun i=>phiBank raw (Fin.cast rfl i))
 rw [hp] at h
 simp only [sourceDot_map,shortRead_map,phaseX_map negate,h]
 exact congrArg (fun t=>(t,sourceDot (f∘d) (upperAdjRow (f∘d) (M.map (portMap f)) (fun i=>phiBank (f∘raw) (Fin.cast rfl i))) (shortReadTape (phaseXBank negate) 33),sourceDot (f∘d) (upperAdjRow (f∘d) (M.map (portMap f)) (fun i=>phiBank (f∘raw) (Fin.cast rfl i))) (shortReadTape (portMap f∘g) 33))) (congrFun h 0)

lemma weightUpper_map (negate sg:Bool)(k:Nat)(f:A→+*B)(d raw:Fin 364→A)(q:PA)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA)(g:Fin 12→PA):
 upperMap f (weightUpperTape negate sg k d raw q D F Ef v e g (n:=33) rfl)=weightUpperTape negate sg k (f∘d) (f∘raw) (portMap f q) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e) (portMap f∘g) (n:=33) rfl:=by
 let M:=portPowSucc d (tag1MAdapt d D F Ef v e 33 rfl) k
 let M':=portPowSucc (f∘d) (tag1MAdapt (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e) 33 rfl) k
 let p:=fun i:Fin 33=>phiBank raw (Fin.cast rfl i)
 let p':=fun i:Fin 33=>phiBank (f∘raw) (Fin.cast rfl i)
 have hm:M.map (portMap f)=M':=by unfold M M';rw [portPowSucc_map,tag1MAdapt_map]
 have hp:portMap f∘p=p':=by funext j;exact congrFun (phi_map f raw) j
 let o:=phaseHsw negate d raw rfl M g
 let o':=phaseHsw negate (f∘d) (f∘raw) rfl M' (portMap f∘g)
 have ho:(portMap f o.1,portMap f o.2.1,portMap f o.2.2)=o':=by
   unfold o o';rw [phaseHsw_map,hm]
 have hh:portMap f o.1=o'.1:=congrArg Prod.fst ho
 have hs:portMap f o.2.1=o'.2.1:=congrArg (fun x=>x.2.1) ho
 have hw:portMap f o.2.2=o'.2.2:=congrArg (fun x=>x.2.2) ho
 have hk3:portMap f (literalRawK d F rfl M p g 2)=literalRawK (f∘d) (portMap f∘F) rfl M' p' (portMap f∘g) 2:=by rw [literalRawK_map,hm,hp]
 have hk6:portMap f (literalRawK d F rfl M p (phaseXBank negate) 5)=literalRawK (f∘d) (portMap f∘F) rfl M' p' (phaseXBank negate) 5:=by rw [literalRawK_map,hm,hp,phaseX_map]
 unfold weightUpperTape upperMap
 simp only [mul_map,signPort_map,slotN_map,literalZ_map,weightLiteralE_map]
 have hfield (N H S Z E N' H' S' Z' E':Port (Fin 364) B)(hN:N=N')(hH:H=H')(hS:S=S')(hZ:Z=Z')(hE:E=E'):PhysicalUpper.mk N H S Z E=PhysicalUpper.mk N' H' S' Z' E':=by simp [hN,hH,hS,hZ,hE]
 apply hfield
 · rfl
 · exact hh
 · exact hs
 · exact congrArg₂ literalZ hh hw
 · rw [hk3,hk6,hh]

#print axioms weightUpper_map
end AtlasD6WeightedUpperMap