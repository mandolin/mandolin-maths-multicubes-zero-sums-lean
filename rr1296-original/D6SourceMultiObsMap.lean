import D6SourceMultiRowMap
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6UpperBankMap AtlasD6UpperRowMap AtlasD6LiftErrorMap D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6LiteralAdjMV Matrix
variable {I A B:Type*}[Fintype I][DecidableEq I][CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (I) A
lemma genericDot_map (f:A→+*B)(d:I→A){n:Nat}(x y:Fin n→PA):
 portMap f (sourceDot d x y)=sourceDot (f∘d) (portMap f∘x) (portMap f∘y):=by
 unfold sourceDot
 rw [foldFn_map]
 congr 1
 apply congrArg List.ofFn
 funext j;exact mul_map f _ _
lemma genericUpperAdj_map (f:A→+*B)(d:I→A){n:Nat}(M:Matrix (Fin n) (Fin n) PA)(phi:Fin n→PA):
 portMap f∘upperAdjRow d M phi=upperAdjRow (f∘d) (M.map (portMap f)) (portMap f∘phi):=by
 funext j
 exact adjport_map f d Mᵀ phi j
lemma genericShortRead_map (f:A→+*B){k:Nat}(p:Fin k→PA)(n:Nat):
 portMap f∘genericShortReadTape p n=genericShortReadTape (portMap f∘p) n:=by
 funext j;exact genericBankTape_map f p j.val
lemma multiXBank_map (f:A→+*B)(eps:A):portMap f∘(multiXBank eps:Fin 2→PA)=multiXBank (f eps):=by
 funext j;fin_cases j <;> simp [multiXBank,Function.comp_apply,const_map,map_ofNat]
lemma multiHsw_map (f:A→+*B)(eps:A)(d:I→A){n:Nat}(hn:n=33)(M:Matrix (Fin n) (Fin n) PA)(p:Fin n→PA)(g:Fin 12→PA):
 let o:=multiHsw eps d hn M p g
 (portMap f o.1,portMap f o.2.1,portMap f o.2.2)=multiHsw (f eps) (f∘d) hn (M.map (portMap f)) (portMap f∘p) (portMap f∘g):=by
 dsimp only [multiHsw]
 have h:=genericUpperAdj_map f d M p
 simp only [genericDot_map,genericShortRead_map,multiXBank_map,h]
 exact congrArg (fun t=>(t,sourceDot (f∘d) (upperAdjRow (f∘d) (M.map (portMap f)) (portMap f∘p)) (genericShortReadTape (multiXBank (f eps)) n),sourceDot (f∘d) (upperAdjRow (f∘d) (M.map (portMap f)) (portMap f∘p)) (genericShortReadTape (portMap f∘g) n))) (congrFun h ⟨0,by omega⟩)
lemma genericColsStep_map (f:A→+*B)(d:I→A)(F:Fin 34→PA)(v:Fin 33→PA)(n:Nat):
 portMap f∘genericColsStep d F v n=genericColsStep (f∘d) (portMap f∘F) (portMap f∘v) n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [genericColsStep,genericVStep_map,ih]
lemma genericCols_map (f:A→+*B)(d:I→A)(F:Fin 34→PA)(v:Fin 33→PA){n:Nat}(hn:n=33):
 (genericCols d F v hn).map (portMap f)=genericCols (f∘d) (portMap f∘F) (portMap f∘v) hn:=by
 ext i j;exact congrFun (genericColsStep_map f d F v j.val) (Fin.cast hn i)
lemma genericPhiY_map (f:A→+*B)(d:I→A){n:Nat}(p:Fin n→PA)(V:Matrix (Fin n) (Fin n) PA):
 portMap f∘genericPhiY d p V=genericPhiY (f∘d) (portMap f∘p) (V.map (portMap f)):=by
 funext j;exact genericDot_map f d p (fun i=>V i j)
lemma genericJacArray_map (f:A→+*B){n:Nat}(M:Matrix (Fin n) (Fin n) PA)(x e p v:Fin n→PA):
 (literalJacArray M x e p v).map (portMap f)=literalJacArray (M.map (portMap f)) (portMap f∘x) (portMap f∘e) (portMap f∘p) (portMap f∘v):=by
 have h:(literalJacBlocks M x e p v).map (portMap f)=literalJacBlocks (M.map (portMap f)) (portMap f∘x) (portMap f∘e) (portMap f∘p) (portMap f∘v):=by
   ext i j
   cases i <;> cases j <;> simp [literalJacBlocks,Matrix.fromBlocks,Function.comp_apply,const_map] <;> split_ifs <;> rfl
 ext i j
 exact congrFun (congrFun h (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
lemma genericJac_map (f:A→+*B)(d:I→A){n:Nat}(M:Matrix (Fin n) (Fin n) PA)(x e p v:Fin n→PA):
 portMap f (literalJacPort d M x e p v)=literalJacPort (f∘d) (M.map (portMap f)) (portMap f∘x) (portMap f∘e) (portMap f∘p) (portMap f∘v):=by
 unfold literalJacPort
 rw [detport_map,genericJacArray_map]
 have h:portMap f∘(fun _:Fin (n+2)=>pConst (I:=I) (0:A))=(fun _:Fin (n+2)=>pConst (0:B)):=by funext j;simp [Function.comp_apply,const_map]
 rw [h]
#print axioms multiHsw_map
#print axioms genericJac_map
end AtlasD6SourceMultiCRT
