import D6MultiUpperReads
import D6MultiWeightedClear
set_option linter.all false
namespace AtlasD6MultiUpper
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore GammaActualUpperFinalChain D6PhysicalActualELiteral AtlasD6WeightedUpper AtlasD6PhaseUpper
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port (Fin 364) A
theorem multiUpper_identity (negate:Bool){m:Nat}(i0:Fin m)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)
 (q:Fin m→PA)(D:Fin m→Fin 10→PA)(F:Fin 34→PA)(Ef:Fin m→Fin 9→PA)
 (α:Fin m→Fin 33→PA)(e:Fin m→Fin 9→PA)(g:Fin 12→PA)
 (hD:∀i,(bankPoly φ d (D i)).Monic)(hD9:∀i,(bankPoly φ d (D i)).natDegree=9)
 (hf:(bankPoly φ d F).Monic)(hn:(bankPoly φ d F).natDegree=33)
 (hα:∀i,(bankPoly φ d (α i)).natDegree<33)
 (hEf:∀i,(bankPoly φ d F)%ₘ(bankPoly φ d (D i))=C (value φ d (q i))*bankPoly φ d (Ef i))
 (he:∀i,(bankPoly φ d (α i))%ₘ(bankPoly φ d (D i))=C (value φ d (q i))*bankPoly φ d (e i))
 (hF:(bankPoly φ d F)=(bankPoly φ d g)^3-GammaActualUpperPE.Pe (intPhase negate:K)):
 let o:=multiUpperTape negate sg wt d raw q D F Ef α e g hn
 4*value φ d o.Z^3-value φ d o.S^6+value φ d o.H^6=(∏i,value φ d (o.N i)^wt i)*value φ d o.E:=by
 let o:=multiUpperTape negate sg wt d raw q D F Ef α e g hn
 have h:=multiUpper_reads negate i0 sg wt φ d raw hd q D F Ef α e g hD hD9 hf hn
 dsimp only at h
 have hs:∀i,(if sg i then (-1:K) else 1)*(if sg i then (-1:K) else 1)=1:=by intro i;cases hh:sg i <;> norm_num [hh]
 have heps:(intPhase negate:K)^6=1:=by cases negate <;> norm_num [intPhase]
 have hb:=actual_upper_from_slots (bankPoly φ d F) hf hn
   (fun i=>bankPoly φ d (D i)) (fun i=>bankPoly φ d (Ef i))
   (fun i=>bankPoly φ d (α i)) (fun i=>bankPoly φ d (e i))
   (fun i=>value φ d (q i)) (fun i=>if sg i then (-1:K) else 1) wt hD hD9 hα hEf he hs
   (bankPoly φ d g) (intPhase negate:K) heps hF (fun i=>value φ d (phiBank raw (Fin.cast hn i)))
 dsimp only at hb
 change 4*value φ d o.Z^3-value φ d o.S^6+value φ d o.H^6=(∏i,value φ d (o.N i)^wt i)*value φ d o.E
 rw [h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
 have hprod:(∏i,value φ d (o.N i)^wt i)=(∏i,((if sg i then (-1:K) else 1)*slotDet (bankPoly φ d (D i)) (bankPoly φ d F) (bankPoly φ d (Ef i)) (bankPoly φ d (α i)) (bankPoly φ d (e i)))^wt i):=by
   apply Finset.prod_congr rfl
   intro i _
   exact congrArg (fun a:K=>a^wt i) (h.1 i)
 rw [hprod]
 exact hb
theorem multiUpper_clear_identity (negate:Bool){m:Nat}(i0:Fin m)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (φ:A→+*K)(hi:Function.Injective φ)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)
 (q:Fin m→PA)(D:Fin m→Fin 10→PA)(F:Fin 34→PA)(Ef:Fin m→Fin 9→PA)
 (α:Fin m→Fin 33→PA)(e:Fin m→Fin 9→PA)(g:Fin 12→PA)
 (hD:∀i,(bankPoly φ d (D i)).Monic)(hD9:∀i,(bankPoly φ d (D i)).natDegree=9)
 (hf:(bankPoly φ d F).Monic)(hn:(bankPoly φ d F).natDegree=33)
 (hα:∀i,(bankPoly φ d (α i)).natDegree<33)
 (hEf:∀i,(bankPoly φ d F)%ₘ(bankPoly φ d (D i))=C (value φ d (q i))*bankPoly φ d (Ef i))
 (he:∀i,(bankPoly φ d (α i))%ₘ(bankPoly φ d (D i))=C (value φ d (q i))*bankPoly φ d (e i))
 (hF:(bankPoly φ d F)=(bankPoly φ d g)^3-GammaActualUpperPE.Pe (intPhase negate:K)):
 let o:=multiUpperTape negate sg wt d raw q D F Ef α e g hn
 let u:=tag1Normal raw (GammaActualRawAST.clearData d (fun i=>readUnaltered (o.N i)) wt (readUnaltered o.H) (readUnaltered o.S) (readUnaltered o.Z) (readUnaltered o.E))
 u.1=(∏i,(o.N i).num^wt i) ∧ 4*u.2.2.2.1^3-u.2.2.1^6+u.2.1^6=u.1*u.2.2.2.2:=by
 exact aggregateClearNormalize φ hi d raw hd _ wt _ _ _ _ (multiUpper_identity negate i0 sg wt φ d raw hd q D F Ef α e g hD hD9 hf hn hα hEf he hF)
#print axioms multiUpper_identity
#print axioms multiUpper_clear_identity
end AtlasD6MultiUpper