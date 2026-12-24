import D6SourceMultiEReadThin
set_option linter.all false
set_option maxHeartbeats 650000
namespace AtlasD6SourceMultiCRT
open AtlasD6MultiUpper AtlasD6SourceExactAudit Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore D6PhysicalActualELiteral AtlasD6WeightedUpper AtlasD6PhaseUpper
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port (I) A
theorem actualMultiUpper_E_def (eps:A){m:Nat}(sg:Fin m→Bool)(wt:Fin m→Nat)
 (d:I→A)(rawPhi:Fin 33→A)(q:Fin m→PA)(D:Fin m→Fin 10→PA)(F:Fin 34→PA)(Ef:Fin m→Fin 9→PA)
 (α:Fin m→Fin 33→PA)(e:Fin m→Fin 9→PA)(g:Fin 12→PA){n:Nat}(hn:n=33):
 let Mi:=fun i=>genericMAdapt d (D i) F (Ef i) (α i) (e i) n hn
 let M:=sourceOrderedProduct d (repeatSlots Mi wt)
 let p:Fin n→PA:=fun i=>pConst (rawPhi (Fin.cast hn i))
 let o:=multiHsw eps d hn M p g
 (actualMultiUpperTape eps sg wt d rawPhi q D F Ef α e g hn).E=
 pMul (pSub d (pMul (pMul (pConst 108) (sourcePow o.1 3)) (genericRawK d F hn M p g 2))
      (genericRawK d F hn M p (multiXBank eps) 5)) (actualMultiScale q sg wt):=rfl
theorem actualMultiUpper_reads (eps:A){m:Nat}(i0:Fin m)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (φ:A→+*K)(d:I→A)(rawPhi:Fin 33→A)(hd:∀i,φ (d i)≠0)
 (q:Fin m→PA)(D:Fin m→Fin 10→PA)(F:Fin 34→PA)(Ef:Fin m→Fin 9→PA)
 (α:Fin m→Fin 33→PA)(e:Fin m→Fin 9→PA)(g:Fin 12→PA)
 (hD:∀i,(crtTapePoly φ d (D i)).Monic)(hD9:∀i,(crtTapePoly φ d (D i)).natDegree=9)
 (hf:(crtTapePoly φ d F).Monic)(hn:(crtTapePoly φ d F).natDegree=33):
 let f:=crtTapePoly φ d F
 let v:=∏i,(mk f (crtTapePoly φ d (α i)))^wt i
 let p : Fin f.natDegree→PA := fun i=>pConst (rawPhi (Fin.cast hn i))
 let X0:=mk f (C (φ eps)+C 18*X)
 let G:=mk f (crtTapePoly φ d g)
 let H:=obs f hf v (value φ d∘p) 1
 let S:=obs f hf v (value φ d∘p) X0
 let W:=obs f hf v (value φ d∘p) G
 let K3:=powerdiff f hf v (value φ d∘p) G 2
 let K6:=powerdiff f hf v (value φ d∘p) X0 5
 let o:=actualMultiUpperTape eps sg wt d rawPhi q D F Ef α e g hn
 (∀i,value φ d (o.N i)=(if sg i then (-1:K) else 1)*GammaActualUpperFinalChain.slotDet (crtTapePoly φ d (D i)) f (crtTapePoly φ d (Ef i)) (crtTapePoly φ d (α i)) (crtTapePoly φ d (e i)))
 ∧ value φ d o.H=H ∧ value φ d o.S=S ∧ value φ d o.Z=3*H*W ∧
 value φ d o.E=(108*H^3*K3-K6)*(∏i,(value φ d (q i)^9*(if sg i then (-1:K) else 1))^wt i):=by
 dsimp only
 let f:=crtTapePoly φ d F
 let v:=∏i,(mk f (crtTapePoly φ d (α i)))^wt i
 let p : Fin f.natDegree→PA := fun i=>pConst (rawPhi (Fin.cast hn i))
 let Mi:=fun i=>genericMAdapt d (D i) F (Ef i) (α i) (e i) _ hn
 let M:=sourceOrderedProduct d (repeatSlots Mi wt)
 have hm:∀i,(Mi i).map (value φ d)=alphaMatrix f hf (mk f (crtTapePoly φ d (α i))) := by
   intro i
   exact genericM_alphaMatrix φ d hd (D i) F (Ef i) (α i) (e i) (hD i) (hD9 i) hf hn
 have hM:=sourceOrderedWeightedAlpha φ d hd f hf (fun i=>mk f (crtTapePoly φ d (α i))) Mi wt hm
 have hh:=multiHsw_reads eps φ d hd f hf hn v M p g hM
 refine ⟨?_,hh.1,hh.2.1,?_,?_⟩
 · intro i
   have h:=genericPhysical_slotN_read φ d hd (D i) F (Ef i) (α i) (e i) (hD i) (hD9 i) hf hn
   simp only [actualMultiUpperTape,value_mul,genericSignPort,value_const];cases hh:sg i <;> simp [h,map_neg]
 · rw [actualMultiUpperTape,literalZ_value]
   exact congrArg₂ (fun a b:K=>3*a*b) hh.1 hh.2.2
 · rw [actualMultiUpper_E_def]
   exact actualUpperE_read eps φ d hd q sg wt (D i0) (Ef i0) (e i0) (hD i0) (hD9 i0) F hf hn v M p g hM
#print axioms actualMultiUpper_reads
end AtlasD6SourceMultiCRT
