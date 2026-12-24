import D5AtlasRawFiniteS0Complete
import D5AtlasRawArbitraryCRT
namespace D5AtlasRawCenterCosetComplete
open D5AtlasRawFiniteS0Complete D5AtlasRawUniformComplete D5AtlasRawUniformS0 D5AtlasRawSmallCompact
open D5AtlasRawLocalSevenBox D5AtlasRawCenterContinuity D5AtlasRawLocalPhase D5AtlasRawPadicNear
open D5AtlasRawInitialActual D5AtlasRawLocalRecLaw D5ActualCommonScale
open D5AtlasRawArbitraryCRT
variable {p:ℕ}[Fact p.Prime]
/-- The exact good predicate with a SPECIFIED center. -/
def AtCenter (P:Fin 5→ℤ_[p])(N:ℕ)(a:Fin 7→ℤ_[p]):Prop:=
  ∃ z:Fin 8→ℤ_[p],
    let x:=liftInput (P,a)
    (∀ i,guards x i≠0)∧Phase8 (target x) z∧
    (∀ i,Padic.valuation (fiveRaw x i)≤(N:ℤ))∧
    Padic.valuation (mRaw (target x) (fun i=>(z i:ℚ_[p])))≤(N:ℤ)∧
    Padic.valuation (deltaRaw (fun i=>(z i:ℚ_[p])))≤(N:ℤ)
theorem center_box (P:Fin 5→ℤ_[p])(hP:P∈targets (p:=p))(N:ℕ)(h:good P N):
    ∃ a:Fin 7→ℤ_[p],∃ n:ℕ,
      ∀ b:Fin 7→ℤ_[p],
        (∀ i,PadicInt.toZModPow n (b i)=PadicInt.toZModPow n (a i))→AtCenter P N b:=by
  obtain ⟨a,z,hG,hPhase,h5,hm,hd⟩:=h
  obtain ⟨n,H⟩:=seven_box (P,a) (target_zero P hP) hG z hPhase
  refine ⟨a,n,?_⟩
  intro b hb
  obtain ⟨z',hP',hG',h5',hm',hd'⟩:=H (P,b) (fun _=>rfl) hb (target_zero P hP)
  refine ⟨z',hG',hP',?_,?_,?_⟩
  · intro i;rw [(h5' i).2]; exact h5 i
  · rw [hm'];exact hm
  · rw [hd'];exact hd

/-- For the SAME original primitive target P, one CRT coset of actual
seven integer centers works at all S0 places. Any translate by the
common product of prime powers retains each genuine physical phase.
No independent center per p remains in the global result; the local
phase may (and generally must) depend on p.
This is a local-box supply theorem, not global Hasse or special ray prime
selection. -/
theorem same_target_center_coset (ps:List PrimePlace)(hn:ps.Nodup)
    (law:∀ p∈ps,p.val=2∨p.val=3→IndexLaw p.val)
    (P b:Fin 5→ℤ)(hC:∑ i,P i^3=0)(hB:∑ i,b i*P i=1):
    ∃ N:ℕ,∃ e:PrimePlace→ℕ,∃ a:Fin 7→ℤ,
      ∀ y:Fin 7→ℤ,∀ p∈ps,
      AtCenter (fun i=>(P i:ℤ_[p.val])) N
        (fun i=>((a i+((ps.map (fun q=>q.val^e q)).prod:ℤ)*y i:ℤ):ℤ_[p.val])):=by
  classical
  obtain ⟨N,H⟩:=same_target_finite_uniform ps.toFinset
    (fun p hp=>law p (by simpa using hp))
  have E:∀ p:PrimePlace,∃ a:Fin 7→ℤ_[p.val],∃ n:ℕ,p∈ps→
    ∀ b:Fin 7→ℤ_[p.val],
      (∀ i,PadicInt.toZModPow n (b i)=PadicInt.toZModPow n (a i))→
      AtCenter (fun i=>(P i:ℤ_[p.val])) N b:=by
    intro p
    by_cases hp:p∈ps
    · obtain ⟨a,n,H'⟩:=center_box _ (integer_primitive p P b hC hB) N
        (H P b hC hB p (by simpa using hp))
      exact ⟨a,n,fun _=>H'⟩
    · exact ⟨fun _=>0,0,fun h=>False.elim (hp h)⟩
  choose loc e he using E
  obtain ⟨a,ha⟩:=actual_n_ET_CRT 7 ps hn e loc
  exact ⟨N,e,a,fun y p hp=>he p hp _ (ha y p hp)⟩
#print axioms center_box
#print axioms same_target_center_coset
end D5AtlasRawCenterCosetComplete

