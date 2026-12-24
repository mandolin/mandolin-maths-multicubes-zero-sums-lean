import D6SourceWeightMap
import D6WeightedClear
import D6CleanActualFinalPoly
set_option linter.all false
namespace AtlasD6SourceExactAudit
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6LiteralAdjMV AtlasD6WeightedUpper AtlasD6WeightedUpperMap AtlasD6PhaseUpper AtlasD6PortMap AtlasD6PortOpsMap AtlasD6UpperBankMap AtlasD6UpperRowMap AtlasD6UpperObsMap AtlasD6UpperTerminalMap AtlasD6UpperPhysicalMap AtlasD6FinalNormalMap
variable {A B K:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][Field K][CharZero K]
local notation "PA" => Port (Fin 364) A
noncomputable def sourceUpperDirect (negate sg:Bool)(k:Nat)(d raw:Fin 364→A)(q:A)(D:Fin 10→PA)(Y E:Fin 9→PA):PhysicalUpper A:=
 let g:=sourceG12 d raw q D Y
 let F:=phaseFbank d negate g
 let w:=physicalW9 d raw D Y
 let v:=sourceV33 d raw q D
 let e:=alphaTailBank raw
 let Ef:=actualEfBank d D Y w E (pConst q)
 sourceWeightUpperTape negate sg k d raw (pConst q) D F Ef v e g (n:=33) rfl
lemma sourceUpperFixed (negate sg:Bool)(k:Nat)(d raw:Fin 364→A)(q:PA)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA)(g:Fin 12→PA){n:Nat}(hn:n=33):
 sourceWeightUpperTape negate sg k d raw q D F Ef v e g hn=sourceWeightUpperTape negate sg k d raw q D F Ef v e g (n:=33) rfl:=by subst n;rfl
lemma sourceUpper_same (negate sg:Bool)(k:Nat)(φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(D:Fin 10→PA)(Y E:Fin 9→PA)(hD:(bankPoly φ d D).Monic)(hD9:(bankPoly φ d D).natDegree=9):
 sourcePhysicalSameChartUpper negate sg k φ d raw hd q D Y E hD hD9=sourceUpperDirect negate sg k d raw q D Y E:=by
 unfold sourcePhysicalSameChartUpper sourceUpperDirect
 rw [sourceUpperFixed]
theorem sourceUpperDirect_map (negate sg:Bool)(k:Nat)(f:A→+*B)(d raw:Fin 364→A)(q:A)(D:Fin 10→PA)(Y E:Fin 9→PA):
 upperMap f (sourceUpperDirect negate sg k d raw q D Y E)=sourceUpperDirect negate sg k (f∘d) (f∘raw) (f q) (portMap f∘D) (portMap f∘Y) (portMap f∘E):=by
 unfold sourceUpperDirect
 simp only [sourceWeightUpper_map,sourceG12_map,phaseF_map,sourceV33_map,actualEf_map,W9_map]
 simp only [const_map,show portMap f∘alphaTailBank raw=alphaTailBank (f∘raw) from bankRaw_map f raw 318 9 _]
#print axioms sourceUpperDirect_map
end AtlasD6SourceExactAudit
