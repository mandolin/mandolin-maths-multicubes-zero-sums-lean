import D5AtlasRawLocalSevenBox
import D5AtlasRawSmallCompact
namespace D5AtlasRawUniformS0
open D5AtlasRawLocalSevenBox D5AtlasRawCenterContinuity D5AtlasRawGuardGrid D5AtlasRawInitialActual
open D5AtlasRawLocalPhase D5AtlasRawSmallCompact D5AtlasRawPadicNear D5ActualAllPlaces
open scoped Topology
open Filter
variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
def good (P:Fin 5→ZP)(n:ℕ):Prop:=
  ∃ a:Fin 7→ZP,∃ z:Fin 8→ZP,
    let x:=liftInput (P,a)
    (∀ i,guards x i≠0)∧Phase8 (target x) z∧
    (∀ i,Padic.valuation (fiveRaw x i)≤(n:ℤ))∧
    Padic.valuation (mRaw (target x) (fun i=>(z i:KP)))≤(n:ℤ)∧
    Padic.valuation (deltaRaw (fun i=>(z i:KP)))≤(n:ℤ)
theorem good_mono (P:Fin 5→ZP)(n m:ℕ)(h:n≤m)(H:good P n):good P m:=by
  obtain ⟨a,z,hG,hP,h5,hM,hD⟩:=H
  have hn:(n:ℤ)≤(m:ℤ):=by exact_mod_cast h
  exact ⟨a,z,hG,hP,fun i=>(h5 i).trans hn,hM.trans hn,hD.trans hn⟩
theorem target_zero (P:Fin 5→ZP)(H:P∈targets (p:=p)):cube (fun i=>(P i:KP))=0:=by
  have h:cubic P=0:=H.1
  have E:=congrArg (fun z:ZP=>(z:KP)) h
  simpa [cubic,cube,Fin.sum_univ_succ,PadicInt.coe_add,PadicInt.coe_pow,add_assoc] using E
theorem actual_pointwise (P:Fin 5→ZP)(hp:P∈targets (p:=p))
    (hG:guardPoly (fun i=>(P i:KP))≠0)(hRec:p=2∨p=3→LocalRec p):
    ∃ a:Fin 7→ZP,∃ z:Fin 8→ZP,
      (∀ i,guards (liftInput (P,a)) i≠0)∧Phase8 (target (liftInput (P,a))) z:=by
  obtain ⟨c,r,w,b1,b2,a2,k2,hS,hF,hE,z,hP⟩:=pointwise_phase P (target_zero P hp) hG hRec
  refine ⟨![c,r,w,b1,b2,a2,k2],z,?_,hP⟩
  intro i
  fin_cases i
  · exact hS
  · exact hF
  · exact hE
theorem finite_bound (x:Input KP)(z:Fin 8→ZP):
    ∃ n:ℕ,(∀ i,Padic.valuation (fiveRaw x i)≤(n:ℤ))∧
      Padic.valuation (mRaw (target x) (fun i=>(z i:KP)))≤(n:ℤ)∧
      Padic.valuation (deltaRaw (fun i=>(z i:KP)))≤(n:ℤ):=by
  let f:Fin 5→ℕ:=fun i=>(Padic.valuation (fiveRaw x i)).toNat
  let n1:ℕ:=Finset.univ.sup f
  let n2:ℕ:=(Padic.valuation (mRaw (target x) (fun i=>(z i:KP)))).toNat
  let n3:ℕ:=(Padic.valuation (deltaRaw (fun i=>(z i:KP)))).toNat
  refine ⟨n1+n2+n3,?_,?_,?_⟩
  · intro i
    have E:f i≤n1:=Finset.le_sup (Finset.mem_univ i)
    dsimp only [f] at E
    omega
  · dsimp only [n2];omega
  · dsimp only [n3];omega
/-- Exact pointwise open neighborhood in the primitive target, after
fixing the seven center parameters from one genuine witness. -/
theorem actual_local (P:Fin 5→ZP)(hp:P∈targets (p:=p))
    (hG:guardPoly (fun i=>(P i:KP))≠0)(hRec:p=2∨p=3→LocalRec p):
    ∃ S:Set (Fin 5→ZP),IsOpen S∧P∈S∧
      ∃ n:ℕ,∀ Q∈S,Q∈targets (p:=p)→good Q n:=by
  obtain ⟨a,z,hGuard,hPhase⟩:=actual_pointwise P hp hG hRec
  let x:=liftInput (P,a)
  obtain ⟨n,h5,hM,hD⟩:=finite_bound x z
  let f:(Fin 5→ZP)→Input KP:=fun Q=>liftInput (Q,a)
  have hF:Continuous f:=by
    change Continuous (fun Q:Fin 5→ZP=>((fun i:Fin 5=>(Q i:KP)),(fun i:Fin 7=>(a i:KP))))
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      exact continuous_subtype_val.comp (continuous_apply i)
    · exact continuous_const
  have E:= (hF.continuousAt (x:=P)).tendsto.eventually (seven_near x (target_zero P hp) hGuard z hPhase)
  have HE:∀ᶠ Q in 𝓝 P,Q∈targets (p:=p)→good Q n:=by
    filter_upwards [E] with Q HQ
    intro hQ
    obtain ⟨z',hPhase',hG',h5',hm',hd'⟩:=HQ (target_zero Q hQ)
    refine ⟨a,z',hG',hPhase',?_,?_,?_⟩
    · intro i;rw [(h5' i).2];exact h5 i
    · rw [hm'];exact hM
    · rw [hd'];exact hD
  obtain ⟨S,hS,hSo,hSP⟩:=mem_nhds_iff.mp HE
  exact ⟨S,hSo,hSP,n,fun Q hQ hT=>hS hQ hT⟩
/-- Fixed p target-independent bound for all seven actual original
moduli, under the explicit pointwise seed existence and p=2/3 local
reciprocity premises. No externally assumed local openness remains,
nor separately chosen center or phase per modulus. -/
theorem uniform_actual (hG:∀ P:Fin 5→ZP,P∈targets (p:=p)→guardPoly (fun i=>(P i:KP))≠0)
    (hRec:p=2∨p=3→LocalRec p):
    ∃ n:ℕ,∀ P∈targets (p:=p),good P n:=
  uniform_bound good good_mono (fun P hp=>actual_local P hp (hG P hp) hRec)
#print axioms good_mono
#print axioms target_zero
#print axioms actual_pointwise
#print axioms finite_bound
#print axioms actual_local
#print axioms uniform_actual
end D5AtlasRawUniformS0




