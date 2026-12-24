import D6SourceMatMul
set_option linter.all false
set_option maxHeartbeats 650000
namespace AtlasD6SourceExactAudit
open AtlasD6WeightedUpper AtlasD6PhaseUpper Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore D6PhysicalActualELiteral AtlasD6PhaseUpper
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
noncomputable def sourcePowSucc {n:Nat}(d:Fin 364→A)(M:Matrix (Fin n) (Fin n) PT):Nat→Matrix (Fin n) (Fin n) PT
 | 0=>M
 | k+1=>sourceMatMul d (sourcePowSucc d M k) M
theorem sourcePowSucc_read (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0){n:Nat}(M:Matrix (Fin n) (Fin n) PT)(k:Nat):
 (sourcePowSucc d M k).map (value φ d)=(M.map (value φ d))^(k+1):=by
 induction k with
 | zero=>simp [sourcePowSucc]
 | succ k ih=>rw [sourcePowSucc,sourceMatMul_read φ d hd,ih];exact (pow_succ _ _).symm
theorem sourcePowSucc_alpha (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(f:K[X])(hf:f.Monic)(α:AdjoinRoot f)
 (M:Matrix (Fin f.natDegree) (Fin f.natDegree) PT)(hM:M.map (value φ d)=alphaMatrix f hf α)(k:Nat):
 (sourcePowSucc d M k).map (value φ d)=alphaMatrix f hf (α^(k+1)):=by
 rw [sourcePowSucc_read φ d hd,hM]
 unfold alphaMatrix
 rw [map_pow]
noncomputable def sourceWeightUpperTape (negate sg:Bool)(k:Nat) (d raw : Fin 364→A) (q : PT)
    (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (α : Fin 33→PT) (e : Fin 9→PT) (g : Fin 12→PT) {n : Nat} (hn : n=33) : PhysicalUpper A :=
  let M := sourcePowSucc d (tag1MAdapt d D f Ef α e n hn) k
  let p : Fin n→PT := fun i=>phiBank raw (Fin.cast hn i)
  let o := phaseHsw negate d raw hn M g
  let K3 := literalRawK d f hn M p g 2
  let K6 := literalRawK d f hn M p (phaseXBank negate) 5
  ⟨pMul (signPort sg) (physicalSlotN d D f Ef α e), o.1, o.2.1, literalZ o.1 o.2.2, weightLiteralE d o.1 K3 K6 q sg k⟩
theorem sourceWeightUpperTape_read (negate sg:Bool)(k:Nat) (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : PT) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (α : Fin 33→PT) (e : Fin 9→PT) (g : Fin 12→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
    (hf : (bankPoly φ d f).Monic) (hn : (bankPoly φ d f).natDegree=33) :
    let F := bankPoly φ d f
    let v := (mk F (bankPoly φ d α))^(k+1)
    let p := fun i : Fin F.natDegree=>value φ d (phiBank raw (Fin.cast hn i))
    let X0 := mk F (C (intPhase negate:K)+C 18*X)
    let G := mk F (bankPoly φ d g)
    let H := obs F hf v p 1
    let S := obs F hf v p X0
    let W := obs F hf v p G
    let K3 := powerdiff F hf v p G 2
    let K6 := powerdiff F hf v p X0 5
    let o := sourceWeightUpperTape negate sg k d raw q D f Ef α e g hn
    value φ d o.N=(if sg then (-1:K) else 1)*GammaActualUpperFinalChain.slotDet (bankPoly φ d D) F (bankPoly φ d Ef) (bankPoly φ d α) (bankPoly φ d e)
    ∧ value φ d o.H=H ∧ value φ d o.S=S ∧ value φ d o.Z=3*H*W ∧
      value φ d o.E=(108*H^3*K3-K6)*(value φ d q^9*(if sg then (-1:K) else 1))^(k+1) := by
  dsimp only
  let F := bankPoly φ d f
  let v := (mk F (bankPoly φ d α))^(k+1)
  let p := fun i : Fin F.natDegree=>phiBank raw (Fin.cast hn i)
  let M0 := tag1MAdapt d D f Ef α e _ hn
  let M := sourcePowSucc d M0 k
  have hM0 := actualM_alphaMatrix φ d hd D f Ef α e hD hD9 hf hn
  have hM := sourcePowSucc_alpha φ d hd F hf (mk F (bankPoly φ d α)) M0 hM0 k
  have hh := phaseHsw_reads negate φ d raw hd F hf hn v M g hM
  have hk3 := literalRawK_value φ d hd D Ef e hD hD9 f hf hn v M p hM g (by decide : 11<33) 2
  have hk6 := literalRawK_value φ d hd D Ef e hD hD9 f hf hn v M p hM (phaseXBank negate) (by decide : 1<33) 5
  rw [phaseXPoly φ d negate] at hk6
  have nh := physical_slotN_read φ d hd D f Ef α e hD hD9 hf hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [sourceWeightUpperTape,value_mul,signPort,value_const];cases sg <;> simp [nh,map_neg]
  · exact hh.1
  · exact hh.2.1
  · rw [sourceWeightUpperTape,literalZ_value]
    exact congrArg₂ (fun x y : K=>3*x*y) hh.1 hh.2.2
  · rw [sourceWeightUpperTape,weightLiteralE_value φ d hd]
    exact congrArg₂ (fun xy z : K=> (xy-z)*(value φ d q^9*(if sg then (-1:K) else 1))^(k+1))
      (congrArg₂ (fun x y : K=>108*x^3*y) hh.1 hk3) hk6


#print axioms sourceWeightUpperTape_read
end AtlasD6SourceExactAudit