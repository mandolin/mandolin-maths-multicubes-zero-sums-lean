import D5AtlasRawPhysicalCenterCoset
namespace D5AtlasRawPhysicalSameW
open D5AtlasRawPhysicalCenterCoset D5AtlasRawS0IntegralModuli D5AtlasRawLocalRecLaw D5ActualCommonScale
open D5AtlasRawLocalSevenBox D5AtlasRawCenterContinuity D5AtlasRawLocalPhase
open D5AtlasRawJointSeed D5AtlasRawInitialActual D5AtlasRawCubicChain
def rawW (P:Fin 5→ℤ)(a:Fin 7→ℤ):Fin 5→ℤ:=
  seedTwo P (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)
theorem rawW_cubic (P:Fin 5→ℤ)(a:Fin 7→ℤ)(h:∑ i,P i^3=0):cube (rawW P a)=0:=by
  exact seed_two_true _ _ _ _ _ _ _ _ (by simpa [cube,Fin.sum_univ_succ,add_assoc] using h)
theorem sameW_map (p:PrimePlace)(P:Fin 5→ℤ)(a:Fin 7→ℤ):
    target (liftInput ((fun i=>(P i:ℤ_[p.val])),fun i=>(a i:ℤ_[p.val])))=
      fun i=>(rawW P a i:ℚ_[p.val]):=by
  have E:=seed_two_map (Int.castRingHom ℚ_[p.val]) P (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)
  simpa [rawW,seedTwo,D5AtlasRawLocalTwo.rawTwo,target,midQ,p0,seed,liftInput,PadicInt.coe_intCast] using E.symm
/-- All S0 phase witnesses refer to just ONE actual integral raw W
computed from the original ordered integer P and a shared center coset,
with no independent per-place center or W and no gcd normalization. -/
theorem sameW_coset (ps:List PrimePlace)(hn:ps.Nodup)
    (law:∀ p∈ps,p.val=2∨p.val=3→IndexLaw p.val)
    (P b:Fin 5→ℤ)(hC:∑ i,P i^3=0)(hB:∑ i,b i*P i=1):
    ∃ N:ℕ,∃ e:PrimePlace→ℕ,∃ a:Fin 7→ℤ,
      ∀ y:Fin 7→ℤ,
      let g:Fin 7→ℤ:=fun i=>a i+((ps.map (fun q=>q.val^e q)).prod:ℤ)*y i
      let W:=rawW P g
      cube W=0∧∀ p∈ps,
        let Pp:Fin 5→ℤ_[p.val]:=fun i=>(P i:ℤ_[p.val])
        let ap:Fin 7→ℤ_[p.val]:=fun i=>(g i:ℤ_[p.val])
        ∃ z:Fin 8→ℤ_[p.val],
          Phase8 (fun i=>(W i:ℚ_[p.val])) z∧
          ∀ i:Fin 7,all7 Pp ap z i≠0∧Padic.valuation ((all7 Pp ap z i:ℤ_[p.val]):ℚ_[p.val])≤(N:ℤ):=by
  obtain ⟨N,e,a,H⟩:=physical_same_target_coset ps hn law P b hC hB
  refine ⟨N,e,a,?_⟩
  intro y
  let g:Fin 7→ℤ:=fun i=>a i+((ps.map (fun q=>q.val^e q)).prod:ℤ)*y i
  refine ⟨rawW_cubic P g hC,?_⟩
  intro p hp
  obtain ⟨z,hP,hM⟩:=H y p hp
  refine ⟨z,?_,hM⟩
  rw [←sameW_map p P g]
  exact hP
#print axioms rawW_cubic
#print axioms sameW_map
#print axioms sameW_coset
end D5AtlasRawPhysicalSameW

