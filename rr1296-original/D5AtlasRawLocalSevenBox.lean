import D5AtlasRawCenterContinuity
namespace D5AtlasRawLocalSevenBox
open D5AtlasRawPadicNear D5AtlasRawCenterContinuity D5AtlasRawAxes D5AtlasRawNormReady D5AtlasRawInitialActual
open D5AtlasRawLocalPhase D5AtlasRawLocalPointwise D5AtlasRawPickCenterBox D5AtlasRawHdGuard D5AtlasRawCenterGuards
open D5AtlasRawGuardGrid D5AtlasRawCubicRatio D5RayMove Filter
open scoped Topology
variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
/-- Actual source guard nonzero ensures original d0/D1/B/D2'/V
are all nonzero and the Hasse beta norm parameter is nonzero. -/
theorem source_ready (x:Input KP)(h:∀ i,guards x i≠0):
    (-4/3:KP)*V (target x)≠0∧(Z (target x))^3-dRaw (target x)≠0:=by
  have E:=h 2
  change strongG (midQ x) (x.2 5) (x.2 6)≠0 at E
  have HB:midQ x 0+midQ x 2≠0:=five_nonzero x h 2
  have HS:=second_unpack (midQ x) (x.2 5) (x.2 6) HB (mul_ne_zero_iff.mp E).1
  exact ⟨mul_ne_zero (by norm_num) HS.2.2.1,sub_ne_zero.mpr (Ne.symm (d_z_ne _ HS.2.2.2.2.2))⟩
/-- Same actual local basepoint + seven quantities, one joint open
neighbourhood of original five P coordinates and all seven centers.
No new choice of phase elsewhere and no separate per-quantity box. -/
theorem seven_near (x:Input KP)(hC:cube x.1=0)(h:∀ i,guards x i≠0)
    (z:Fin 8→ZP)(H:Phase8 (target x) z):
    ∀ᶠ y in 𝓝 x, cube y.1=0→∃ z':Fin 8→ZP,
      Phase8 (target y) z'∧(∀ i,guards y i≠0)∧
      (∀ i,fiveRaw y i≠0∧Padic.valuation (fiveRaw y i)=Padic.valuation (fiveRaw x i))∧
      Padic.valuation (mRaw (target y) (fun i=>(z' i:KP)))=Padic.valuation (mRaw (target x) (fun i=>(z i:KP)))∧
      Padic.valuation (deltaRaw (fun i=>(z' i:KP)))=Padic.valuation (deltaRaw (fun i=>(z i:KP))):=by
  obtain ⟨hc,hz⟩:=source_ready x h
  have HT:=target_cubic x hC
  obtain ⟨out,_,Hout⟩:=padic_phase_near (target x) HT hc hz z H
  have H1:∀ᶠ y in 𝓝 x,∀ i,fiveRaw y i≠0∧Padic.valuation (fiveRaw y i)=Padic.valuation (fiveRaw x i):=
    finite_valuation_open fiveRaw x five_cont.continuousAt (five_nonzero x h)
  have H2:∀ᶠ y in 𝓝 x,∀ i,guards y i≠0∧Padic.valuation (guards y i)=Padic.valuation (guards x i):=
    finite_valuation_open guards x guards_cont.continuousAt h
  have H3:=target_cont.continuousAt.tendsto.eventually Hout
  filter_upwards [H1,H2,H3] with y h5 hg hP
  intro hy
  obtain ⟨z',E,HP,hm,hd⟩:=hP (target_cubic y hy)
  refine ⟨z',HP,fun i=>(hg i).1,h5,?_,?_⟩
  · rw [show (fun i=>(z' i:KP))=out (target y) from funext E];exact hm
  · rw [show (fun i=>(z' i:KP))=out (target y) from funext E];exact hd
def liftInput (x:Input ZP):Input KP:=(fun i=>(x.1 i:KP),fun i=>(x.2 i:KP))
/-- Every genuine open field neighbourhood gives a single finite
prime-power box in the actual 12 integral coordinates. -/
theorem eventual_box (x:Input ZP)(Pred:Input KP→Prop)
    (H:∀ᶠ y in 𝓝 (liftInput x),Pred y):
    ∃ n:ℕ,∀ y:Input ZP,
      (∀ i:Fin 5,PadicInt.toZModPow n (y.1 i)=PadicInt.toZModPow n (x.1 i))→
      (∀ i:Fin 7,PadicInt.toZModPow n (y.2 i)=PadicInt.toZModPow n (x.2 i))→
      Pred (liftInput y):=by
  obtain ⟨ε,hε,Hε⟩:=Metric.eventually_nhds_iff.mp H
  obtain ⟨n,hn⟩:=PadicInt.exists_pow_neg_lt p hε
  refine ⟨n,?_⟩
  intro y h1 h2
  apply Hε
  apply lt_of_le_of_lt _ hn
  rw [Prod.dist_eq,max_le_iff]
  constructor
  · have E(i:Fin 5):dist ((y.1 i:ZP):KP) ((x.1 i:ZP):KP)≤(p:ℝ)^(-(n:ℤ)):=
      D5ActualAdicPrecision.residue_dist_le n _ _ (h1 i)
    exact (dist_pi_le_iff (le_trans dist_nonneg (E 0))).2 E
  · have E(i:Fin 7):dist ((y.2 i:ZP):KP) ((x.2 i:ZP):KP)≤(p:ℝ)^(-(n:ℤ)):=
      D5ActualAdicPrecision.residue_dist_le n _ _ (h2 i)
    exact (dist_pi_le_iff (le_trans dist_nonneg (E 0))).2 E
/-- Actual precise one-box result at a given base point. This is the
local-open premise required by compactness, conditional on a true
local phase witness and initial source guards, not on uniform Lp. -/
theorem seven_box (x:Input ZP)(hC:cube (liftInput x).1=0)(h:∀ i,guards (liftInput x) i≠0)
    (z:Fin 8→ZP)(H:Phase8 (target (liftInput x)) z):
    ∃ n:ℕ,∀ y:Input ZP,
      (∀ i:Fin 5,PadicInt.toZModPow n (y.1 i)=PadicInt.toZModPow n (x.1 i))→
      (∀ i:Fin 7,PadicInt.toZModPow n (y.2 i)=PadicInt.toZModPow n (x.2 i))→
      cube (liftInput y).1=0→∃ z':Fin 8→ZP,
      Phase8 (target (liftInput y)) z'∧(∀ i,guards (liftInput y) i≠0)∧
      (∀ i,fiveRaw (liftInput y) i≠0∧Padic.valuation (fiveRaw (liftInput y) i)=Padic.valuation (fiveRaw (liftInput x) i))∧
      Padic.valuation (mRaw (target (liftInput y)) (fun i=>(z' i:KP)))=Padic.valuation (mRaw (target (liftInput x)) (fun i=>(z i:KP)))∧
      Padic.valuation (deltaRaw (fun i=>(z' i:KP)))=Padic.valuation (deltaRaw (fun i=>(z i:KP))):=
  eventual_box x _ (seven_near (liftInput x) hC h z H)
#print axioms source_ready
#print axioms seven_near
#print axioms eventual_box
#print axioms seven_box
end D5AtlasRawLocalSevenBox

