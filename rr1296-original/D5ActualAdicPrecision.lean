import D5ActualGuard
namespace D5ActualAdicPrecision
open D5ActualCommonScale D5ActualPadicCRT D5ActualGuard
variable {p:ℕ}[Fact p.Prime]

theorem residue_dist_le (n:ℕ)(x y:ℤ_[p])
    (h:PadicInt.toZModPow n x=PadicInt.toZModPow n y):
    dist x y≤(p:ℝ)^(-(n:ℤ)):=by
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,h,sub_self]

theorem residue_continuous_precision {Y:Type*}[MetricSpace Y]
    (f:(Fin 6→ℤ_[p])→Y)(x:Fin 6→ℤ_[p])(hf:ContinuousAt f x)
    (ε:ℝ)(hε:0<ε):
    ∃ n:ℕ,∀ y:Fin 6→ℤ_[p],(∀ i,PadicInt.toZModPow n (y i)=PadicInt.toZModPow n (x i))→
      dist (f y) (f x)<ε:=by
  obtain ⟨δ,hδ,H⟩:=Metric.continuousAt_iff.mp hf ε hε
  obtain ⟨n,hn⟩:=PadicInt.exists_pow_neg_lt p hδ
  refine ⟨n,fun y hy=>H ?_⟩
  apply lt_of_le_of_lt _ hn
  apply (dist_pi_le_iff (le_trans dist_nonneg (residue_dist_le n _ _ (hy 0)))).2
  exact fun i=>residue_dist_le n _ _ (hy i)

/-- Finite same-target neighborhood assembly. Pred may be supplied
    via the preceding genuine continuity theorem at each p. Keeping
    dependent metric instances out of this statement avoids typeclass
    ambiguity in the place-dependent family. -/
theorem actual_simultaneous_delta_neighborhood
    (ps:List PrimePlace)(hn:ps.Nodup)
    (d A:ℚ)(loc:∀ p:PrimePlace,Fin 6→ℤ_[p.val])
    (Pred:∀ p:PrimePlace,(Fin 6→ℤ_[p.val])→Prop)
    (h:∀ p:PrimePlace,∃ n:ℕ,∀ y:Fin 6→ℤ_[p.val],
      (∀ i,PadicInt.toZModPow n (y i)=PadicInt.toZModPow n (loc p i))→Pred p y):
    ∃ x:Fin 6→ℤ,IsUnit (mkSix d A (fun i=>(x i:ℚ))) ∧
      ∀ p,p∈ps→Pred p (fun i=>(x i:ℤ_[p.val])):=by
  classical
  choose n Hn using h
  obtain ⟨x,hx,hCRT⟩:=actual_delta_CRT_unit ps hn n loc d A
  refine ⟨x,hx,?_⟩
  intro p hp
  exact Hn p _ (hCRT p hp)

#print axioms residue_continuous_precision
#print axioms actual_simultaneous_delta_neighborhood
end D5ActualAdicPrecision
