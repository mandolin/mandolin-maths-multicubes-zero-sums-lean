import D6WeightedUpperMap
import D6LabelLateMap
import D6MultiWeightedClear
set_option linter.all false
namespace AtlasD6WeightedOutput
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT
open AtlasD6WeightedUpper AtlasD6WeightedUpperMap AtlasD6PhaseUpper AtlasD6PortMap AtlasD6PortOpsMap AtlasD6UpperBankMap AtlasD6UpperPhysicalMap AtlasD6FinalNormalMap
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
noncomputable def weightDirect (negate sg:Bool)(k:Nat)(d raw:Fin 364→A)(q:A)(D:Fin 10→PA)(Y E:Fin 9→PA):PhysicalUpper A:=
 let g:=physicalG12 d raw q D Y
 let F:=phaseFbank d negate g
 let w:=physicalW9 d raw D Y
 let v:=physicalV33 d raw q D
 let e:=alphaTailBank raw
 let Ef:=actualEfBank d D Y w E (pConst q)
 weightUpperTape negate sg k d raw (pConst q) D F Ef v e g (n:=33) rfl
lemma weightFixed (negate sg:Bool)(k:Nat)(d raw:Fin 364→A)(q:PA)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA)(g:Fin 12→PA){n:Nat}(hn:n=33):
 weightUpperTape negate sg k d raw q D F Ef v e g hn=weightUpperTape negate sg k d raw q D F Ef v e g (n:=33) rfl:=by subst n;rfl
lemma weight_same {K:Type*}[Field K][CharZero K](negate sg:Bool)(k:Nat)(φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(D:Fin 10→PA)(Y E:Fin 9→PA)(hD:(bankPoly φ d D).Monic)(hD9:(bankPoly φ d D).natDegree=9):
 weightPhysicalSameChartUpper negate sg k φ d raw hd q D Y E hD hD9=weightDirect negate sg k d raw q D Y E:=by
 unfold weightPhysicalSameChartUpper weightDirect
 rw [weightFixed]
lemma weightDirect_map (negate sg:Bool)(k:Nat)(f:A→+*B)(d raw:Fin 364→A)(q:A)(D:Fin 10→PA)(Y E:Fin 9→PA):
 upperMap f (weightDirect negate sg k d raw q D Y E)=weightDirect negate sg k (f∘d) (f∘raw) (f q) (portMap f∘D) (portMap f∘Y) (portMap f∘E):=by
 unfold weightDirect
 simp only [weightUpper_map,G12_map,phaseF_map,V33_map,actualEf_map,W9_map,const_map,show portMap f∘alphaTailBank raw=alphaTailBank (f∘raw) from bankRaw_map f raw 318 9 _]
def weightOutDirect (d raw:Fin 364→A)(o:PhysicalUpper A)(w:Nat):A×A×A×A×A:=
 tag1Normal raw (weightedClear d (readUnaltered o.N) (readUnaltered o.H) (readUnaltered o.S) (readUnaltered o.Z) (readUnaltered o.E) w)
lemma weightedClear_map (f:A→+*B)(d:Fin 364→A)(N H S Z E:PA)(w:Nat):
 tupleMap f (weightedClear d (readUnaltered N) (readUnaltered H) (readUnaltered S) (readUnaltered Z) (readUnaltered E) w)=
 weightedClear (f∘d) (readUnaltered (portMap f N)) (readUnaltered (portMap f H)) (readUnaltered (portMap f S)) (readUnaltered (portMap f Z)) (readUnaltered (portMap f E)) w:=by
 unfold weightedClear tupleMap
 rw [GammaActualRawAST.map_clearData]
 rfl
lemma weightOutDirect_map (f:A→+*B)(d raw:Fin 364→A)(o:PhysicalUpper A)(w:Nat):
 tupleMap f (weightOutDirect d raw o w)=weightOutDirect (f∘d) (f∘raw) (upperMap f o) w:=by
 unfold weightOutDirect
 rw [normal_map,weightedClear_map]
 rfl
#print axioms weightDirect_map
#print axioms weightOutDirect_map
end AtlasD6WeightedOutput