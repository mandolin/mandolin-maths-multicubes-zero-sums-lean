import D5RaySecondReady
import D5RayPrimitiveInteger
namespace D5RayFirstGlobalWitness
open D5RayMove D5RayFirstAxisRoute D5RayFirstResidue D5RayFirstResidueScale D5RayFirstGCDBox D5RayFirstGCDActual
open D5RayPrimitiveScale D5RayPrimitiveInteger D5RayToOrdered

def YInt (x y w l z a b:ℤ):Fin 5→ℤ:=Yscaled (x+y) (w+l) x y w l z a b

/-- A single actual first selected center and same primitive Q,
    with distinct local inside-S and outside-S receipts, imply all
    FirstAt conditions globally. The local witnesses are normalized
    to Q by the actual same unit, not independently chosen targets. -/
theorem first_selected_all (S:Finset ℕ)(x y w l z a b d:ℤ)(Q c:Fin 5→ℤ)
    (hY:∀ i,YInt x y w l z a b i=d*Q i)(hPrim:∑ i,c i*Q i=1)
    (hInside:∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      5≤p→p∈S→∃ s:ℚ_[p],s≠0∧∃ P:Fin 5→ℤ_[p],
        Good (fun i=>PadicInt.toZMod (P i)) ∧
        ∀ i,(YInt x y w l z a b i:ℚ_[p])=s*(P i:ℚ_[p]))
    (hOutside:∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      5≤p→p∉S→FirstAt (fun i=>(YInt x y w l z a b i:ZMod p))):
    ∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      5≤p→FirstAt (fun i=>(Q i:ZMod p)):=by
  intro p hp
  letI:Fact p.Prime:=⟨hp⟩
  intro h5
  by_cases H:p∈S
  · obtain ⟨s,hs,P,hGood,hP⟩:=hInside p hp h5 H
    obtain ⟨u,hu⟩:=actual_primitive_scale (p:=p) (YInt x y w l z a b) Q c d hY hPrim P s hs hP (good_primitive P hGood)
    have hG:=good_scale_invariant P (fun i=>(Q i:ℤ_[p])) u hu hGood
    have HE:(fun i=>PadicInt.toZMod (Q i:ℤ_[p]))=(fun i=>(Q i:ZMod p)):=by
      funext i;simp only [map_intCast]
    rw [HE] at hG
    exact Or.inl hG
  · have hA:=hOutside p hp h5 H
    have hCast (i:Fin 5):(YInt x y w l z a b i:ZMod p)=(d:ZMod p)*(Q i:ZMod p):=by
      have E:=congrArg (Int.castRingHom (ZMod p)) (hY i)
      rw [map_mul] at E
      exact E
    have hd:(d:ZMod p)≠0:=by
      intro E
      have H0 (i:Fin 5):(YInt x y w l z a b i:ZMod p)=0:=by rw [hCast,E,zero_mul]
      rcases hA with H|H
      · apply H.1
        dsimp;rw [H0,H0,zero_add]
      · apply H.2.1
        dsimp;rw [H0,H0,zero_add]
    exact firstAt_scale (fun i=>(YInt x y w l z a b i:ZMod p)) (fun i=>(Q i:ZMod p)) (d:ZMod p) hd hCast hA
#print axioms first_selected_all
end D5RayFirstGlobalWitness
