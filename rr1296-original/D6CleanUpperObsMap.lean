import D6CleanUpperRowMap
namespace AtlasD6UpperObsMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6UpperBankMap AtlasD6UpperRowMap AtlasD6LiftErrorMap D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6LiteralAdjMV Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma sourceDot_map (f:A→+*B)(d:Fin 364→A){n:Nat}(x y:Fin n→PA):
 portMap f (sourceDot d x y)=sourceDot (f∘d) (portMap f∘x) (portMap f∘y):=by
 unfold sourceDot
 rw [foldFn_map]
 congr 1
 apply congrArg List.ofFn
 funext j;exact mul_map f _ _
lemma upperAdj_map (f:A→+*B)(d:Fin 364→A){n:Nat}(M:Matrix (Fin n) (Fin n) PA)(phi:Fin n→PA):
 portMap f∘upperAdjRow d M phi=upperAdjRow (f∘d) (M.map (portMap f)) (portMap f∘phi):=by
 funext j
 exact adjport_map f d Mᵀ phi j
lemma shortRead_map (f:A→+*B){k:Nat}(p:Fin k→PA)(n:Nat):
 portMap f∘shortReadTape p n=shortReadTape (portMap f∘p) n:=by
 funext j;exact bank_map f p j.val
lemma sourceX_map (f:A→+*B):portMap f∘(sourceXBank:Fin 2→PA)=sourceXBank:=by
 funext j;fin_cases j <;> simp [sourceXBank,Function.comp_apply,const_map,map_ofNat]
lemma phi_map (f:A→+*B)(raw:Fin 364→A):portMap f∘phiBank raw=phiBank (f∘raw):=bankRaw_map f raw 327 33 _
lemma Hsw_map (f:A→+*B)(d raw:Fin 364→A){n:Nat}(hn:n=33)(M:Matrix (Fin n) (Fin n) PA)(g:Fin 12→PA):
 let o:=literalHsw d raw hn M g
 (portMap f o.1,portMap f o.2.1,portMap f o.2.2)=literalHsw (f∘d) (f∘raw) hn (M.map (portMap f)) (portMap f∘g):=by
 subst n
 unfold literalHsw
 have hp:(portMap f∘(fun i:Fin 33=>phiBank raw (Fin.cast rfl i)))=(fun i:Fin 33=>phiBank (f∘raw) (Fin.cast rfl i)):=by funext j;exact congrFun (phi_map f raw) j
 have h:=upperAdj_map f d M (fun i=>phiBank raw (Fin.cast rfl i))
 rw [hp] at h
 simp only [sourceDot_map,shortRead_map,sourceX_map,h]
 exact congrArg (fun t=>(t,sourceDot (f∘d) (upperAdjRow (f∘d) (M.map (portMap f)) (fun i=>phiBank (f∘raw) (Fin.cast rfl i))) (shortReadTape sourceXBank 33),sourceDot (f∘d) (upperAdjRow (f∘d) (M.map (portMap f)) (fun i=>phiBank (f∘raw) (Fin.cast rfl i))) (shortReadTape (portMap f∘g) 33))) (congrFun h 0)
lemma actualColsStep_map (f:A→+*B)(d:Fin 364→A)(F:Fin 34→PA)(v:Fin 33→PA)(n:Nat):
 portMap f∘actualColsStep d F v n=actualColsStep (f∘d) (portMap f∘F) (portMap f∘v) n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [actualColsStep,vStep_map,ih]
lemma actualCols_map (f:A→+*B)(d:Fin 364→A)(F:Fin 34→PA)(v:Fin 33→PA){n:Nat}(hn:n=33):
 (actualCols d F v hn).map (portMap f)=actualCols (f∘d) (portMap f∘F) (portMap f∘v) hn:=by
 ext i j;exact congrFun (actualColsStep_map f d F v j.val) (Fin.cast hn i)
lemma actualPhiY_map (f:A→+*B)(d:Fin 364→A){n:Nat}(p:Fin n→PA)(V:Matrix (Fin n) (Fin n) PA):
 portMap f∘actualPhiY d p V=actualPhiY (f∘d) (portMap f∘p) (V.map (portMap f)):=by
 funext j;exact sourceDot_map f d p (fun i=>V i j)
lemma literalJacArray_map (f:A→+*B){n:Nat}(M:Matrix (Fin n) (Fin n) PA)(x e p v:Fin n→PA):
 (literalJacArray M x e p v).map (portMap f)=literalJacArray (M.map (portMap f)) (portMap f∘x) (portMap f∘e) (portMap f∘p) (portMap f∘v):=by
 have h:(literalJacBlocks M x e p v).map (portMap f)=literalJacBlocks (M.map (portMap f)) (portMap f∘x) (portMap f∘e) (portMap f∘p) (portMap f∘v):=by
   ext i j
   cases i <;> cases j <;> simp [literalJacBlocks,Matrix.fromBlocks,Function.comp_apply,const_map] <;> split_ifs <;> rfl
 ext i j
 exact congrFun (congrFun h (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
lemma literalJac_map (f:A→+*B)(d:Fin 364→A){n:Nat}(M:Matrix (Fin n) (Fin n) PA)(x e p v:Fin n→PA):
 portMap f (literalJacPort d M x e p v)=literalJacPort (f∘d) (M.map (portMap f)) (portMap f∘x) (portMap f∘e) (portMap f∘p) (portMap f∘v):=by
 unfold literalJacPort
 rw [detport_map,literalJacArray_map]
 have h:portMap f∘(fun _:Fin (n+2)=>pConst (I:=Fin 364) (0:A))=(fun _:Fin (n+2)=>pConst (0:B)):=by funext j;simp [Function.comp_apply,const_map]
 rw [h]
#print axioms Hsw_map
#print axioms literalJac_map
end AtlasD6UpperObsMap