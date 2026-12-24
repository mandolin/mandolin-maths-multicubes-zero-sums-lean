import D5AtlasRawCenterCosetComplete
import D5AtlasRawS0IntegralModuli
namespace D5AtlasRawPhysicalCenterCoset
open D5AtlasRawCenterCosetComplete D5AtlasRawS0IntegralModuli D5AtlasRawLocalRecLaw D5ActualCommonScale
open D5AtlasRawLocalSevenBox D5AtlasRawCenterContinuity D5AtlasRawLocalPhase D5AtlasRawPadicNear
variable {p:ℕ}[Fact p.Prime]
/-- The seven bounded values are genuine nonzero original polynomial
values in Zp, including the exact Delta and m, not normalized surrogates.
The two norm equations remain on precisely the same raw center. -/
theorem physical_center (P:Fin 5→ℤ_[p])(N:ℕ)(a:Fin 7→ℤ_[p])(H:AtCenter P N a):
    ∃ z:Fin 8→ℤ_[p],
      Phase8 (target (liftInput (P,a))) z∧
      ∀ i:Fin 7,all7 P a z i≠0∧Padic.valuation ((all7 P a z i:ℤ_[p]):ℚ_[p])≤(N:ℤ):=by
  obtain ⟨z,hG,hP,h5,hm,hd⟩:=H
  let x:=liftInput (P,a)
  have hm0:mRaw (target x) (fun i=>(z i:ℚ_[p]))≠0:=by rw [←mRaw_norm];exact hP.2.1
  have hd0:deltaRaw (fun i=>(z i:ℚ_[p]))≠0:=hP.2.2.1
  have E:=physical_integral P a z
  refine ⟨z,hP,?_⟩
  have J (i:Fin 7)(v:ℚ_[p])(hEq:((all7 P a z i:ℤ_[p]):ℚ_[p])=v)(hv:v≠0)(hN:Padic.valuation v≤(N:ℤ)):
      all7 P a z i≠0∧Padic.valuation ((all7 P a z i:ℤ_[p]):ℚ_[p])≤(N:ℤ):=by
    refine ⟨?_,by rw [hEq];exact hN⟩
    intro h
    apply hv
    rw [h] at hEq
    simpa using hEq.symm
  intro i
  fin_cases i
  · exact J 0 _ (E.1 0) (five_nonzero x hG 0) (h5 0)
  · exact J 1 _ (E.1 1) (five_nonzero x hG 1) (h5 1)
  · exact J 2 _ (E.1 2) (five_nonzero x hG 2) (h5 2)
  · exact J 3 _ (E.1 3) (five_nonzero x hG 3) (h5 3)
  · exact J 4 _ (E.1 4) (five_nonzero x hG 4) (h5 4)
  · exact J 5 _ E.2.1 hd0 hd
  · exact J 6 _ E.2.2 hm0 hm

/-- Combined same original P, one shared seven-center integer coset,
per-place true phase, and seven nonzero actual bounded values. The only
external assumption for this local theorem is the standard local norm
index at p=2/3. Global Hasse and special-prime selection are not asserted. -/
theorem physical_same_target_coset (ps:List PrimePlace)(hn:ps.Nodup)
    (law:∀ p∈ps,p.val=2∨p.val=3→IndexLaw p.val)
    (P b:Fin 5→ℤ)(hC:∑ i,P i^3=0)(hB:∑ i,b i*P i=1):
    ∃ N:ℕ,∃ e:PrimePlace→ℕ,∃ a:Fin 7→ℤ,
      ∀ y:Fin 7→ℤ,∀ p∈ps,
      let Pp:Fin 5→ℤ_[p.val]:=fun i=>(P i:ℤ_[p.val])
      let ap:Fin 7→ℤ_[p.val]:=fun i=>((a i+((ps.map (fun q=>q.val^e q)).prod:ℤ)*y i:ℤ):ℤ_[p.val])
      ∃ z:Fin 8→ℤ_[p.val],
        Phase8 (target (liftInput (Pp,ap))) z∧
        ∀ i:Fin 7,all7 Pp ap z i≠0∧Padic.valuation ((all7 Pp ap z i:ℤ_[p.val]):ℚ_[p.val])≤(N:ℤ):=by
  obtain ⟨N,e,a,H⟩:=same_target_center_coset ps hn law P b hC hB
  exact ⟨N,e,a,fun y p hp=>physical_center _ N _ (H y p hp)⟩
#print axioms physical_center
#print axioms physical_same_target_coset
end D5AtlasRawPhysicalCenterCoset
