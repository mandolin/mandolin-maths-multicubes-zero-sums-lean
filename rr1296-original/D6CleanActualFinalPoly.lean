import D6CleanUpperPhysicalMap
namespace AtlasD6ActualFinalPoly
open AtlasD6PortMap AtlasD6UpperBankMap AtlasD6UpperPhysicalMap AtlasD6ActualLatePoly AtlasD6GenericGuard AtlasD6FinalNormalMap AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6AllActualRoots AtlasD6ActualFourFold AtlasD6ActualStartupSession AtlasD6ActualLowerSession
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6PhysicalActualELiteral
noncomputable section
def upperDirect {A:Type*}[CommRing A][Nontrivial A](d raw:Fin 364→A)(q:A)(D:Fin 10→Port (Fin 364) A)(Y E:Fin 9→Port (Fin 364) A):PhysicalUpper A:=
 let g:=physicalG12 d raw q D Y
 let F:=fTag1Bank d g
 let w:=physicalW9 d raw D Y
 let v:=physicalV33 d raw q D
 let e:=alphaTailBank raw
 let Ef:=actualEfBank d D Y w E (pConst q)
 physicalUpperTape d raw (pConst q) D F Ef v e g (n:=33) rfl
lemma upperFixed {A:Type*}[CommRing A][Nontrivial A](d raw:Fin 364→A)(q:Port (Fin 364) A)(D:Fin 10→Port (Fin 364) A)(F:Fin 34→Port (Fin 364) A)(Ef:Fin 9→Port (Fin 364) A)(v:Fin 33→Port (Fin 364) A)(e:Fin 9→Port (Fin 364) A)(g:Fin 12→Port (Fin 364) A){n:Nat}(hn:n=33):
 physicalUpperTape d raw q D F Ef v e g hn=physicalUpperTape d raw q D F Ef v e g (n:=33) rfl:=by subst n;rfl
lemma upper_same {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K](φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(D:Fin 10→Port (Fin 364) A)(Y E:Fin 9→Port (Fin 364) A)(hD:(bankPoly φ d D).Monic)(hD9:(bankPoly φ d D).natDegree=9):
 physicalSameChartUpper φ d raw hd q D Y E hD hD9=upperDirect d raw q D Y E:=by
 unfold physicalSameChartUpper upperDirect
 rw [upperFixed]
lemma upperDirect_map {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B](f:A→+*B)(d raw:Fin 364→A)(q:A)(D:Fin 10→Port (Fin 364) A)(Y E:Fin 9→Port (Fin 364) A):
 upperMap f (upperDirect d raw q D Y E)=upperDirect (f∘d) (f∘raw) (f q) (portMap f∘D) (portMap f∘Y) (portMap f∘E):=by
 unfold upperDirect
 simp only [physicalUpper_map,G12_map,F_map,V33_map,actualEf_map,W9_map]

 simp only [const_map,show portMap f∘alphaTailBank raw=alphaTailBank (f∘raw) from bankRaw_map f raw 318 9 _]
def upperP:PhysicalUpper PP:=upperDirect bankP rawP pQ364 lateDP lateYP lateEP
def upperQ (v:Fin 364→ℤ):PhysicalUpper ℚ:=upperDirect (d (fullBase (fun _=>1) v) v) (rawQ v) (q v)
 (lateDD (d (fullBase (fun _=>1) v) v) (rawQ v) (q v) (stQ v).G false)
 (lateY (d (fullBase (fun _=>1) v) v) (rawQ v) (q v) (stQ v).G false (A0 (fullBase (fun _=>1) v) v).a (A0 (fullBase (fun _=>1) v) v).b (A0 (fullBase (fun _=>1) v) v).c)
 (lateE (d (fullBase (fun _=>1) v) v) (rawQ v) (q v) (stQ v).G false (A0 (fullBase (fun _=>1) v) v).a (A0 (fullBase (fun _=>1) v) v).b (A0 (fullBase (fun _=>1) v) v).c (stQ v).H (stQ v).err)
lemma evalUpper (v:Fin 364→ℤ):upperMap (ev v) upperP=upperQ v:=by
 unfold upperP upperQ
 rw [upperDirect_map,evalBank,evalRaw,evalq,evalLateD,evalLateY,evalLateE]
attribute [local irreducible] upperP upperQ
def outDirect {A:Type*}[CommRing A](d raw:Fin 364→A)(o:PhysicalUpper A):A×A×A×A×A:=
 tag1Normal raw (tag1Clear d (readUnaltered o.N) (readUnaltered o.H) (readUnaltered o.S) (readUnaltered o.Z) (readUnaltered o.E))
def outP:=outDirect bankP rawP upperP
def outQ (v:Fin 364→ℤ):=outDirect (d (fullBase (fun _=>1) v) v) (rawQ v) (upperQ v)
lemma evalOut (v:Fin 364→ℤ):tupleMap (ev v) outP=outQ v:=by
 unfold outP outQ outDirect
 rw [final_map,evalBank,evalRaw]
 exact congrArg (outDirect (d (fullBase (fun _=>1) v) v) (rawQ v)) (evalUpper v)
#print axioms evalOut
end
end AtlasD6ActualFinalPoly