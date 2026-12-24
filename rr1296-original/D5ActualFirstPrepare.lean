import D5RayFirstGuardSelect
import D5RayNormalizeFive
namespace D5ActualFirstPrepare
open D5RayFirstGuardSelect D5RayFirstGlobalSelect D5RayFirstGlobalWitness D5RayFirstResidue D5RayFirstSelectedOutside D5RayMove D5RayOutsideFirst D5RayNormalizeFive D5RaySelectionInterface D5RayFirstAvoid

theorem first_prepare (law:FiveRaySelectionLaw)(x y w l z:ℤ)(c:Fin 5→ℤ)
    (hC:x^3+y^3+w^3+l^3+z^3=0)(hPrim:∑ i,c i*(![x,y,w,l,z]:Fin 5→ℤ) i=1)
    (hu:x+y≠0)(hv:w+l≠0)(hs:x+y+w+l≠0)(hyw:y+w≠0)
    (hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0):
    ∃ a b d:ℤ, a≠0∧0<d∧(x+y)*a^2+(w+l)*b^2≠0∧
      ∃ Q c':Fin 5→ℤ,(∀ i,YInt x y w l z a b i=d*Q i)∧∑ i,c' i*Q i=1∧
      Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0∧
      Q 0+Q 2≠0∧Q 1+Q 3≠0∧Q 1+Q 4≠0∧
      (Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0∧
      (∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
        5≤p→FirstAt (fun i=>(Q i:ZMod p))):=by
  let Y (a b:ℤ):Fin 5→ℤ:=YInt x y w l z a b
  have huQ:(x:ℚ)+y≠0:=by exact_mod_cast hu
  have hvQ:(w:ℚ)+l≠0:=by exact_mod_cast hv
  have hsQ:(x:ℚ)+y+((w:ℚ)+l)≠0:=by
    rw [←add_assoc];exact_mod_cast hs
  have hKQ:((x:ℚ)+y)*((x:ℚ)-y)^2+((w:ℚ)+l)*((w:ℚ)-l)^2≠0:=by exact_mod_cast hK
  obtain ⟨bad,hbad⟩:=finite_bad_ratios (x:ℚ) (y:ℚ) (w:ℚ) (l:ℚ) (z:ℚ) huQ hvQ hsQ hKQ
  obtain ⟨a,b,ha,hG,hab,S,hI,hO⟩:=select_first_center law x y w l z c hC hPrim hu hv hs hyw hK bad
  let R:=firstQ (x:ℚ) (y:ℚ) (w:ℚ) (l:ℚ) (z:ℚ) (a:ℚ) (b:ℚ)
  obtain ⟨hD,hB,hA,hV,hk⟩:=hbad (a:ℚ) (b:ℚ) (by exact_mod_cast ha) hab
  change R 0+R 2≠0 at hB
  change R 1+R 3≠0 at hA
  change R 1+R 4≠0 at hV
  change secondK R≠0 at hk
  have ER (i:Fin 5):(Y a b i:ℚ)=R i:=by
    fin_cases i <;> simp [Y,YInt,R,D5RayFirstGCDBox.Yscaled,firstQ,firstD,firstJ,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow]
  have hYB:Y a b 0+Y a b 2≠0:=by intro E;apply hB;rw [←ER,←ER,←Int.cast_add,E,Int.cast_zero]
  have hYA:Y a b 1+Y a b 3≠0:=by intro E;apply hA;rw [←ER,←ER,←Int.cast_add,E,Int.cast_zero]
  have hYV:Y a b 1+Y a b 4≠0:=by intro E;apply hV;rw [←ER,←ER,←Int.cast_add,E,Int.cast_zero]
  have hYK:(Y a b 0+Y a b 2)*(Y a b 0-Y a b 2)^2+(Y a b 1+Y a b 4)*(Y a b 1-Y a b 4)^2≠0:=by
    intro E
    apply hk
    unfold secondK
    simp only [←ER,←Int.cast_add,←Int.cast_sub,←Int.cast_mul,←Int.cast_pow,E,Int.cast_zero]
  have hn:∃ i,Y a b i≠0:=by
    by_contra! H
    exact hYB (by rw [H,H,zero_add])
  obtain ⟨d,hd,Q,c',hY,hPrim'⟩:=normalize_five (Y a b) hn
  have hCQ:(x:ℚ)^3+(y:ℚ)^3+(w:ℚ)^3+(l:ℚ)^3+(z:ℚ)^3=0:=by exact_mod_cast hC
  have hCY:Y a b 0^3+Y a b 1^3+Y a b 2^3+Y a b 3^3+Y a b 4^3=0:=by
    have E:=first_cubic (x:ℚ) (y:ℚ) (w:ℚ) (l:ℚ) (z:ℚ) (a:ℚ) (b:ℚ) hCQ
    change R 0^3+R 1^3+R 2^3+R 3^3+R 4^3=0 at E
    simp only [←ER,←Int.cast_pow,←Int.cast_add] at E
    exact_mod_cast E
  refine ⟨a,b,d,ha,hd,?_,Q,c',hY,hPrim',?_,?_,?_,?_,?_,?_⟩
  · unfold firstD at hD;exact_mod_cast hD
  · apply mul_left_cancel₀ (pow_ne_zero 3 (ne_of_gt hd))
    rw [mul_zero]
    simp only [hY] at hCY
    linear_combination hCY
  · intro E;apply hYB;rw [hY,hY,←mul_add,E,mul_zero]
  · intro E;apply hYA;rw [hY,hY,←mul_add,E,mul_zero]
  · intro E;apply hYV;rw [hY,hY,←mul_add,E,mul_zero]
  · intro E;apply hYK
    simp only [hY]
    linear_combination d^3*E
  · exact first_selected_all S x y w l z a b d Q c' hY hPrim' hI hO
#print axioms first_prepare
end D5ActualFirstPrepare
