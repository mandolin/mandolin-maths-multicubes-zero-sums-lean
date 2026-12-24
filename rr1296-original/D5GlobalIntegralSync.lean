import D5FinitePhaseBad
import D5GlobalPhaseTransfer
namespace D5GlobalIntegralSync
open QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5PhasePolynomial
open D5ActualCommonScale D5PhaseSync D5PhaseVectorReplay D5LocalPhaseFamily
open D5OuterPrecisionRecover D5GlobalPhaseTransfer D5OutsidePhase D5RationalIntegral D5FinitePhaseBad
open D5PhaseReplay D5ActualGuard

/-- A single fixed eta and same arithmetic data. Enlarging the chosen
    primes before the delta CRT gives exact global integral original
    coordinates while preserving all originally requested local residues. -/
theorem fixed_eta_integral_sync (ps:List PrimePlace)
    (d U V c Z X Y:ℚ)(hd:d≠0)(hU:U≠0)(hV:V≠0)
    (w:Tri (U*V))(eta:Q (U*V))
    (hw:IsUnit (mkSix d (U*V) (triCoords (U*V) w)))(he:IsUnit eta)
    (hh:IsUnit ((QuadraticAlgebra.C (c*V):Q (U*V))*⟨V*Y,X⟩))
    (hphase:triNorm d (U*V) w*star eta=((QuadraticAlgebra.C (c*V):Q (U*V))*⟨V*Y,X⟩)*eta)
    (hBase:mkSix d (U*V) (triCoords (U*V) w)*star (mkSix d (U*V) (triCoords (U*V) w))=
      D5OuterLocalBridge.beta d (U*V) (c*V) Z)
    (x:∀ p:PrimePlace,Fin 8→ℤ_[p.val])(hAt:∀ p,PhaseAt p d U V c Z X Y (x p))
    (n:PrimePlace→ℕ):
    ∃ R:ℕ,0<R ∧ ∃ δ:Fin 6→ℤ,IsUnit (mkSix d (U*V) (fun i=>(δ i:ℚ))) ∧
      ∃ z:Fin 8→ℤ,
      (∀ i,(z i:ℚ)=decodeQ V (globalVec d (U*V) (R:ℚ) w eta δ) i) ∧
      (∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,∀ i,
        PadicInt.toZModPow (n p) (z i:ℤ_[p.val])=PadicInt.toZModPow (n p) ((u:ℤ_[p.val])*x p i)):=by
  let A:=U*V
  let H0:Q A:=(QuadraticAlgebra.C (c*V):Q A)*⟨V*Y,X⟩
  obtain ⟨qs,hn,hps,hbad⟩:=actual_finite_phase_bad ps d A V hV w eta
  obtain ⟨R,hR,δ,hδ,hOut,hNear⟩:=
    actual_sync_from_global_phase qs hn d A hd (mul_ne_zero hU hV) w eta H0 hw he hh hphase
      (fun p=>vAt p U V (x p)) (fun p=>lAt p U V (x p))
      (fun p _=>(hAt p).1) (by
        intro p hp
        rw [D5BetaBaseChange.local_seed_beta p d A (c*V) Z w hBase]
        exact (hAt p).2.2.1) (fun p _=>(hAt p).2.2.2)
      (fun p=>precision p V (n p)) (fun p=>precision_pos p V hV (n p))
  let g:=globalVec d A (R:ℚ) w eta δ
  have hR0:(R:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt hR)
  have hIn:∀ p,p∈qs→∃ u:ℤ_[p.val]ˣ,∃ y:Fin 8→ℤ_[p.val],∀ i,
    (y i:LF p)=((decodeQ V g i:ℚ):LF p) ∧
    PadicInt.toZModPow (n p) (y i)=PadicInt.toZModPow (n p) ((u:ℤ_[p.val])*x p i):=by
    intro p hp
    obtain ⟨u,hu⟩:=hNear p hp
    rw [encoded_target] at hu
    obtain ⟨y,hy⟩:=decode_precision p V hV (n p) (x p) u (fun i=>((g i:ℚ):LF p)) hu
    refine ⟨u,y,?_⟩
    intro i
    obtain ⟨hy1,hy2⟩:=hy i
    rw [decode_base_change] at hy1
    exact ⟨hy1,hy2⟩
  have hAll:∀ i p,(decodeQ V g i:LF p)∈PadicInt.subring p.val:=by
    intro i p
    by_cases hp:p∈qs
    · obtain ⟨u,y,hy⟩:=hIn p hp
      rw [←(hy i).1]
      exact (y i).property
    · obtain ⟨hdi,hAi,hwi,hei,hvi⟩:=hbad p hp
      have hRval:Padic.valuation ((R:ℚ):LF p)=0:=by
        rw [Rat.cast_natCast]
        exact hOut p hp
      have H:=local_decode_integral p d A (R:ℚ) V w eta δ hdi hAi hwi hei hR0 hV hRval hvi i
      rw [decode_base_change] at H
      exact H
  choose z hz using fun i=>rational_all_p_integral (decodeQ V g i) (hAll i)
  refine ⟨R,hR,δ,hδ,z,hz,?_⟩
  intro p hp
  obtain ⟨u,y,hy⟩:=hIn p (hps p hp)
  refine ⟨u,?_⟩
  intro i
  have E:(z i:ℤ_[p.val])=y i:=by
    apply Subtype.ext
    rw [PadicInt.coe_intCast,←Rat.cast_intCast,hz i,←(hy i).1]
  rw [E]
  exact (hy i).2

#print axioms fixed_eta_integral_sync
end D5GlobalIntegralSync

