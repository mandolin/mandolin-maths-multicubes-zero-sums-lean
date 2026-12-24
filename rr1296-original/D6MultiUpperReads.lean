import D6MultiUpperTape
set_option linter.all false
set_option maxHeartbeats 650000
namespace AtlasD6MultiUpper
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore D6PhysicalActualELiteral AtlasD6WeightedUpper AtlasD6PhaseUpper
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port (Fin 364) A
theorem multiUpper_reads (negate:Bool){m:Nat}(i0:Fin m)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)
 (q:Fin m→PA)(D:Fin m→Fin 10→PA)(F:Fin 34→PA)(Ef:Fin m→Fin 9→PA)
 (α:Fin m→Fin 33→PA)(e:Fin m→Fin 9→PA)(g:Fin 12→PA)
 (hD:∀i,(bankPoly φ d (D i)).Monic)(hD9:∀i,(bankPoly φ d (D i)).natDegree=9)
 (hf:(bankPoly φ d F).Monic)(hn:(bankPoly φ d F).natDegree=33):
 let f:=bankPoly φ d F
 let v:=∏i,(mk f (bankPoly φ d (α i)))^wt i
 let p:=fun i:Fin f.natDegree=>value φ d (phiBank raw (Fin.cast hn i))
 let X0:=mk f (C (intPhase negate:K)+C 18*X)
 let G:=mk f (bankPoly φ d g)
 let H:=obs f hf v p 1
 let S:=obs f hf v p X0
 let W:=obs f hf v p G
 let K3:=powerdiff f hf v p G 2
 let K6:=powerdiff f hf v p X0 5
 let o:=multiUpperTape negate sg wt d raw q D F Ef α e g hn
 (∀i,value φ d (o.N i)=(if sg i then (-1:K) else 1)*GammaActualUpperFinalChain.slotDet (bankPoly φ d (D i)) f (bankPoly φ d (Ef i)) (bankPoly φ d (α i)) (bankPoly φ d (e i)))
 ∧ value φ d o.H=H ∧ value φ d o.S=S ∧ value φ d o.Z=3*H*W ∧
 value φ d o.E=(108*H^3*K3-K6)*(∏i,(value φ d (q i)^9*(if sg i then (-1:K) else 1))^wt i):=by
 dsimp only
 let f:=bankPoly φ d F
 let v:=∏i,(mk f (bankPoly φ d (α i)))^wt i
 let p:=fun i:Fin f.natDegree=>phiBank raw (Fin.cast hn i)
 let Mi:=fun i=>tag1MAdapt d (D i) F (Ef i) (α i) (e i) _ hn
 let M:=orderedPortProduct d (repeatSlots Mi wt)
 have hm:∀i,(Mi i).map (value φ d)=alphaMatrix f hf (mk f (bankPoly φ d (α i))) := by
   intro i
   exact actualM_alphaMatrix φ d hd (D i) F (Ef i) (α i) (e i) (hD i) (hD9 i) hf hn
 have hM:=physical_ordered_weighted_alpha φ d hd f hf (fun i=>mk f (bankPoly φ d (α i))) Mi wt hm
 have hh:=phaseHsw_reads negate φ d raw hd f hf hn v M g hM
 have hk3:=literalRawK_value φ d hd (D i0) (Ef i0) (e i0) (hD i0) (hD9 i0) F hf hn v M p hM g (by decide : 11<33) 2
 have hk6:=literalRawK_value φ d hd (D i0) (Ef i0) (e i0) (hD i0) (hD9 i0) F hf hn v M p hM (phaseXBank negate) (by decide : 1<33) 5
 rw [phaseXPoly φ d negate] at hk6
 refine ⟨?_,hh.1,hh.2.1,?_,?_⟩
 · intro i
   have h:=physical_slotN_read φ d hd (D i) F (Ef i) (α i) (e i) (hD i) (hD9 i) hf hn
   simp only [multiUpperTape,value_mul,signPort,value_const];cases hh:sg i <;> simp [h,map_neg]
 · rw [multiUpperTape,literalZ_value]
   exact congrArg₂ (fun a b:K=>3*a*b) hh.1 hh.2.2
 · simp only [multiUpperTape,value_mul,value_pSub φ d hd,multiScale_read,value_const,map_ofNat,sourcePow_value]
   exact congrArg₂ (fun a b:K=>(a-b)*(∏i,(value φ d (q i)^9*(if sg i then (-1:K) else 1))^wt i))
      (congrArg₂ (fun a b:K=>108*a^3*b) hh.1 hk3) hk6
#print axioms multiUpper_reads
end AtlasD6MultiUpper