import D5AtlasRawLocalFirst
import D5RaySecondGlobalWitness
namespace D5AtlasRawLocalSecond
open D5RayMove D5AtlasRawAxes D5AtlasRawLocalFirst D5RaySecondGlobalWitness D5RaySecondResidue D5RayFirstResidue D5RayBoxPrecision
variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
local notation "bar" => PadicInt.toZMod (p:=p)

theorem good_scale_integral (Q P:Fin 5→ZP)(s:KP)
    (hQ:D5RayFirstAxisRoute.Good (fun i=>bar (P i)))
    (H:∀ i,(Q i:KP)=s*(P i:KP)):‖s‖≤1:=by
  have H02:bar (P 0) + bar (P 2)≠0:=hQ.1
  have hP:∃ i:Fin 5,IsUnit (P i):=by
    by_cases e:bar (P 0)=0
    · refine ⟨2,D5PadicSplitUnits.unit_of_residue_ne_zero _ ?_⟩
      simpa [e] using H02
    · exact ⟨0,D5PadicSplitUnits.unit_of_residue_ne_zero _ e⟩
  obtain ⟨i,hi⟩:=hP
  have hi':‖(P i:KP)‖=1:=(PadicInt.isUnit_iff.mp hi)
  have E:‖(Q i:KP)‖=‖s‖:=by rw [H i,norm_mul,hi',mul_one]
  rw [←E]
  exact (Q i).property

/-- Raw SECOND divided move: normalize only locally. Since the raw
    integral Q equals s P with P Good, s is integral. Choose centers
    (s*a,k), not (a,k/s). Then actual W=s^3*secondW P a k. -/
theorem raw_scaled_second (Q P:Fin 5→ZP)(s:KP)(hs:s≠0)
    (hGood:D5RayFirstAxisRoute.Good (fun i=>bar (P i)))
    (H:∀ i,(Q i:KP)=s*(P i:KP))
    (h5:4<Fintype.card (ZMod p)):
    ∃ a k:ZP,∃ n:ℕ,∀ a' k':ZP,
      PadicInt.toZModPow n a'=PadicInt.toZModPow n a→
      PadicInt.toZModPow n k'=PadicInt.toZModPow n k→
      ∃ t:KP,t≠0∧∃ W:Fin 5→ZP,SecondAt (fun i=>bar (W i))∧
        ∀ i,((secondW Q a' k' i:ZP):KP)=t*(W i:KP):=by
  classical
  let sg:ZP:=⟨s,good_scale_integral Q P s hGood H⟩
  obtain ⟨ar,kr,hW⟩:=second_S_residue (fun i=>bar (P i)) (Or.inl hGood) h5
  obtain ⟨a,ha⟩:=ZMod.ringHom_surjective bar ar
  obtain ⟨k,hk⟩:=ZMod.ringHom_surjective bar kr
  let W:=secondW P a k
  let T:=secondW Q (sg*a) k
  have Qeq:(fun i=>(Q i:KP))=(fun i=>s*(P i:KP)):=funext H
  have ET(i:Fin 5):(T i:KP)=s^3*(W i:KP):=by
    have M1:=congrFun (second_map (PadicInt.Coe.ringHom (p:=p)) Q (sg*a) k) i
    have M2:=congrFun (second_map (PadicInt.Coe.ringHom (p:=p)) P a k) i
    change (T i:KP)=secondW (fun i=>(Q i:KP)) ((sg*a:ZP):KP) (k:KP) i at M1
    change (W i:KP)=secondW (fun i=>(P i:KP)) (a:KP) (k:KP) i at M2
    rw [M1,M2,Qeq,PadicInt.coe_mul,show (sg:KP)=s from rfl,D5AtlasRawLocalFirst.second_scale]
    change s*secondW (fun i=>(P i:KP)) (s*(a:KP)) (s*(k:KP)) i=_
    rw [D5AtlasRawLocalFirst.second_center_scale]
    ring
  have goodW:SecondAt (fun i=>bar (W i)):=by
    have E:=second_map bar P a k
    rw [ha,hk] at E
    rw [E]
    exact hW
  obtain ⟨n,hn⟩:=PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr (pow_ne_zero 3 hs))
  refine ⟨sg*a,k,n,?_⟩
  intro a' k' ha' hk'
  let T':=secondW Q a' k'
  have Hcon(i:Fin 5):PadicInt.toZModPow n (T' i)=PadicInt.toZModPow n (T i):=by
    have E:=congrFun (second_map (PadicInt.toZModPow n) Q a' k') i
    have E0:=congrFun (second_map (PadicInt.toZModPow n) Q (sg*a) k) i
    rw [ha',hk'] at E
    exact E.trans E0.symm
  choose W' HW' hW' using fun i=>normalize_perturb (s^3) (pow_ne_zero 3 hs) (T i) (T' i) (W i) (ET i) n hn (Hcon i)
  refine ⟨s^3,pow_ne_zero 3 hs,W',?_,HW'⟩
  rw [show (fun i=>bar (W' i))=(fun i=>bar (W i)) from funext hW']
  exact goodW
#print axioms good_scale_integral
#print axioms raw_scaled_second
end D5AtlasRawLocalSecond


