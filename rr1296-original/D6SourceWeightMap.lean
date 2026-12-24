import D6SourceCorrectBanks
set_option linter.all false
namespace AtlasD6SourceExactAudit
open Matrix D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6LiteralAdjMV
open AtlasD6WeightedUpper AtlasD6WeightedUpperMap AtlasD6PhaseUpper AtlasD6PortMap AtlasD6PortOpsMap AtlasD6UpperBankMap AtlasD6UpperRowMap AtlasD6UpperObsMap AtlasD6UpperTerminalMap AtlasD6UpperPhysicalMap
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma sourceMatMul_map (f:A→+*B)(d:Fin 364→A){n:Nat}(M N:Matrix (Fin n) (Fin n) PA):
 (sourceMatMul d M N).map (portMap f)=sourceMatMul (f∘d) (M.map (portMap f)) (N.map (portMap f)):=by
 ext i j
 change (⟨f (∑k,flat d (M i k) (maxMat M)*flat d (N k j) (maxMat N)),fun l=>maxMat M l+maxMat N l⟩:Port (Fin 364) B)=
   ⟨∑k,flat (f∘d) (portMap f (M i k)) (maxMat (M.map (portMap f)))*flat (f∘d) (portMap f (N k j)) (maxMat (N.map (portMap f))),fun l=>maxMat (M.map (portMap f)) l+maxMat (N.map (portMap f)) l⟩
 simp only [maxMat_map]
 congr 1
 simp only [map_sum,map_mul,flat_map]
lemma sourcePowSucc_map (f:A→+*B)(d:Fin 364→A){n:Nat}(M:Matrix (Fin n) (Fin n) PA)(k:Nat):
 (sourcePowSucc d M k).map (portMap f)=sourcePowSucc (f∘d) (M.map (portMap f)) k:=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [sourcePowSucc,sourceMatMul_map,ih,sourcePowSucc]
lemma sourceG12_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(D:Fin 10→PA)(Y:Fin 9→PA):
 portMap f∘sourceG12 d raw q D Y=sourceG12 (f∘d) (f∘raw) (f q) (portMap f∘D) (portMap f∘Y):=by
 funext i
 by_cases h:i.val<9
 · simp only [Function.comp_apply,sourceG12,h,if_true]
   exact congrFun (G12_map f d raw q D Y) i
 · simp only [Function.comp_apply,sourceG12,h,if_false]
   exact congrFun (g0_map f raw) i
lemma sourceV33_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(D:Fin 10→PA):
 portMap f∘sourceV33 d raw q D=sourceV33 (f∘d) (f∘raw) (f q) (portMap f∘D):=by
 funext i
 by_cases h:i.val<9
 · simp only [Function.comp_apply,sourceV33,h,if_true]
   exact congrFun (V33_map f d raw q D) i
 · simp only [Function.comp_apply,sourceV33,h,if_false]
   exact congrFun (bankRaw_map f raw 285 33 _) i
lemma sourceWeightUpper_map (negate sg:Bool)(k:Nat)(f:A→+*B)(d raw:Fin 364→A)(q:PA)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA)(g:Fin 12→PA):
 upperMap f (sourceWeightUpperTape negate sg k d raw q D F Ef v e g (n:=33) rfl)=sourceWeightUpperTape negate sg k (f∘d) (f∘raw) (portMap f q) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e) (portMap f∘g) (n:=33) rfl:=by
 let M:=sourcePowSucc d (tag1MAdapt d D F Ef v e 33 rfl) k
 let M':=sourcePowSucc (f∘d) (tag1MAdapt (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e) 33 rfl) k
 let p:=fun i:Fin 33=>phiBank raw (Fin.cast rfl i)
 let p':=fun i:Fin 33=>phiBank (f∘raw) (Fin.cast rfl i)
 have hm:M.map (portMap f)=M':=by unfold M M';rw [sourcePowSucc_map,tag1MAdapt_map]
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
 unfold sourceWeightUpperTape upperMap
 simp only [mul_map,signPort_map,slotN_map,literalZ_map,weightLiteralE_map]
 have hfield (N H S Z E N' H' S' Z' E':Port (Fin 364) B)(hN:N=N')(hH:H=H')(hS:S=S')(hZ:Z=Z')(hE:E=E'):PhysicalUpper.mk N H S Z E=PhysicalUpper.mk N' H' S' Z' E':=by simp [hN,hH,hS,hZ,hE]
 apply hfield
 · rfl
 · exact hh
 · exact hs
 · exact congrArg₂ literalZ hh hw
 · rw [hk3,hk6,hh]


#print axioms sourceWeightUpper_map
end AtlasD6SourceExactAudit