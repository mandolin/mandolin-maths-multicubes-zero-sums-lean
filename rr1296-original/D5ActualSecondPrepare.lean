import D5RaySecondGuardSelect
import D5RaySecondGlobalSelect
import D5RayNormalizeFive
namespace D5ActualSecondPrepare
open D5RaySecondGuardSelect D5RaySecondGlobalSelect D5RaySecondSelectedOutside D5RaySecondResidue D5RaySecondGlobalWitness D5RayFirstResidue D5RayMove D5RayNormalizeFive D5RaySelectionInterface D5RaySecondAvoid

theorem second_cubic (Q:Fin 5→ℤ)(a k:ℤ)(hC:Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0):
    let W:=secondW Q a k
    W 0^3+W 1^3+W 2^3+W 3^3+W 4^3=0:=by
  simp [secondW]
  linear_combination (a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2)^3*hC

theorem second_prepare (law:FiveRaySelectionLaw)(Q:Fin 5→ℤ)
    (hC:Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0)
    (hB:Q 0+Q 2≠0)(hA:Q 1+Q 3≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0)
    (HQ:∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
       5≤p→FirstAt (fun i=>(Q i:ZMod p))):
    ∃ a k d:ℤ,a≠0∧0<d∧a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2≠0∧
      ∃ W c:Fin 5→ℤ,(∀ i,secondW Q a k i=d*W i)∧∑ i,c i*W i=1∧
        W 0^3+W 1^3+W 2^3+W 3^3+W 4^3=0∧
        W 0+W 2≠0∧W 1+W 3≠0∧(W 0+W 2)+(W 1+W 3)≠0∧
        (W 0+W 2)^3+(W 1+W 3)^3+4*W 4^3≠0∧
        (∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
          5≤p→SecondAt (fun i=>(W i:ZMod p))):=by
  let q:Fin 5→ℚ:=fun i=>Q i
  have hBq:q 0+q 2≠0:=by dsimp [q];exact_mod_cast hB
  have hAq:q 1+q 3≠0:=by dsimp [q];exact_mod_cast hA
  have hvq:q 1+q 4≠0:=by dsimp [q];exact_mod_cast hv
  have hKq:(q 0+q 2)*(q 0-q 2)^2+(q 1+q 4)*(q 1-q 4)^2≠0:=by dsimp [q];exact_mod_cast hK
  obtain ⟨bad,hbad⟩:=finite_bad_ratios q hBq hAq hvq hKq
  obtain ⟨a,k,ha,hG,hab,H⟩:=select_second_center law Q hC hB hA hv hK HQ bad
  let R:=secondW q (a:ℚ) (k:ℚ)
  obtain ⟨hD,hV,hS,hN⟩:=hbad (a:ℚ) (k:ℚ) (by exact_mod_cast ha) hab
  change finalV R≠0 at hV
  change finalU R+finalV R≠0 at hS
  change finalNormGuard R≠0 at hN
  let Y:=secondW Q a k
  have ER (i:Fin 5):(Y i:ℚ)=R i:=by
    fin_cases i <;> simp [Y,R,q,secondW,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow]
  have hd':a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2≠0:=by dsimp [q] at hD;exact_mod_cast hD
  have hYU:Y 0+Y 2≠0:=by
    rw [(second_actual_UV Q a k).1]
    exact mul_ne_zero hB hd'
  have hYV:Y 1+Y 3≠0:=by intro E;apply hV;unfold finalV;rw [←ER,←ER,←Int.cast_add,E,Int.cast_zero]
  have hYS:(Y 0+Y 2)+(Y 1+Y 3)≠0:=by
    intro E;apply hS;unfold finalU finalV
    simp only [←ER,←Int.cast_add,E,Int.cast_zero]
  have hYN:(Y 0+Y 2)^3+(Y 1+Y 3)^3+4*Y 4^3≠0:=by
    intro E;apply hN;unfold finalNormGuard finalU finalV
    have HC:((Y 0+Y 2:ℤ):ℚ)^3+((Y 1+Y 3:ℤ):ℚ)^3+4*(Y 4:ℚ)^3=0:=by exact_mod_cast E
    simpa only [←ER,←Int.cast_add] using HC
  have hn:∃ i,Y i≠0:=by by_contra! H0;exact hYU (by rw [H0,H0,zero_add])
  obtain ⟨d,hd,W,c,hY,hPrim⟩:=normalize_five Y hn
  have HC:=second_cubic Q a k hC
  change Y 0^3+Y 1^3+Y 2^3+Y 3^3+Y 4^3=0 at HC
  refine ⟨a,k,d,ha,hd,hd',W,c,hY,hPrim,?_,?_,?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 3 (ne_of_gt hd))
    rw [mul_zero]
    simp only [hY] at HC
    linear_combination HC
  · intro E;apply hYU;rw [hY,hY,←mul_add,E,mul_zero]
  · intro E;apply hYV;rw [hY,hY,←mul_add,E,mul_zero]
  · intro E;apply hYS;simp only [hY];linear_combination d*E
  · intro E;apply hYN;simp only [hY];linear_combination d^3*E
  · exact second_selected_all Q W a k d hY H
#print axioms second_cubic
#print axioms second_prepare
end D5ActualSecondPrepare
