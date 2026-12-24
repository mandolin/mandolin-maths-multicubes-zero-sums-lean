import D6SourceMultiActualUpperRead
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore GammaActualUpperFinalChain D6PhysicalActualELiteral AtlasD6WeightedUpper AtlasD6PhaseUpper
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port (I) A
theorem actualMultiUpper_identity (eps:A){m:Nat}(i0:Fin m)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (φ:A→+*K)(d:I→A)(rawPhi:Fin 33→A)(hd:∀i,φ (d i)≠0)
 (q:Fin m→PA)(D:Fin m→Fin 10→PA)(F:Fin 34→PA)(Ef:Fin m→Fin 9→PA)
 (α:Fin m→Fin 33→PA)(e:Fin m→Fin 9→PA)(g:Fin 12→PA)
 (hD:∀i,(crtTapePoly φ d (D i)).Monic)(hD9:∀i,(crtTapePoly φ d (D i)).natDegree=9)
 (hf:(crtTapePoly φ d F).Monic)(hn:(crtTapePoly φ d F).natDegree=33)
 (hα:∀i,(crtTapePoly φ d (α i)).natDegree<33)
 (hEf:∀i,(crtTapePoly φ d F)%ₘ(crtTapePoly φ d (D i))=C (value φ d (q i))*crtTapePoly φ d (Ef i))
 (he:∀i,(crtTapePoly φ d (α i))%ₘ(crtTapePoly φ d (D i))=C (value φ d (q i))*crtTapePoly φ d (e i))
 (heps:(φ eps)^6=1)
 (hF:(crtTapePoly φ d F)=(crtTapePoly φ d g)^3-GammaActualUpperPE.Pe (φ eps)):
 let o:=actualMultiUpperTape eps sg wt d rawPhi q D F Ef α e g hn
 4*value φ d o.Z^3-value φ d o.S^6+value φ d o.H^6=(∏i,value φ d (o.N i)^wt i)*value φ d o.E:=by
 let o:=actualMultiUpperTape eps sg wt d rawPhi q D F Ef α e g hn
 have h:=actualMultiUpper_reads eps i0 sg wt φ d rawPhi hd q D F Ef α e g hD hD9 hf hn
 dsimp only at h
 have hs:∀i,(if sg i then (-1:K) else 1)*(if sg i then (-1:K) else 1)=1:=by intro i;cases hh:sg i <;> norm_num [hh]
 have hb:=actual_upper_from_slots (crtTapePoly φ d F) hf hn
   (fun i=>crtTapePoly φ d (D i)) (fun i=>crtTapePoly φ d (Ef i))
   (fun i=>crtTapePoly φ d (α i)) (fun i=>crtTapePoly φ d (e i))
   (fun i=>value φ d (q i)) (fun i=>if sg i then (-1:K) else 1) wt hD hD9 hα hEf he hs
   (crtTapePoly φ d g) (φ eps) heps hF (value φ d ∘ (fun i=>pConst (rawPhi (Fin.cast hn i))))
 dsimp only at hb
 change 4*value φ d o.Z^3-value φ d o.S^6+value φ d o.H^6=(∏i,value φ d (o.N i)^wt i)*value φ d o.E
 rw [h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
 have hprod:(∏i,value φ d (o.N i)^wt i)=(∏i,((if sg i then (-1:K) else 1)*slotDet (crtTapePoly φ d (D i)) (crtTapePoly φ d F) (crtTapePoly φ d (Ef i)) (crtTapePoly φ d (α i)) (crtTapePoly φ d (e i)))^wt i):=by
   apply Finset.prod_congr rfl
   intro i _
   exact congrArg (fun a:K=>a^wt i) (h.1 i)
 rw [hprod]
 exact hb

#print axioms actualMultiUpper_identity
end AtlasD6SourceMultiCRT
