import D5RayNormalizedPair
import D5RayPrimitiveInteger
import D5RayBoxPrecision
import D5RayFirstGlobalWitness
namespace D5RayFirstIntegerBox
open D5RayNormalizedPair D5RayPrimitiveInteger D5RayBoxPrecision D5RayFirstAllLocal D5RayFirstGlobalWitness D5RayMove D5RayFirstAxisRoute
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]
theorem actual_integer_box (x y w l z:ℤ)(c:Fin 5→ℤ)
    (hC:x^3+y^3+w^3+l^3+z^3=0)(hPrim:∑ i,c i*(![x,y,w,l,z]:Fin 5→ℤ) i=1)
    (hu:x+y≠0)(hv:w+l≠0)(hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0)
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0):
    ∃ a b:ℕ,∃ n:ℕ,∀ a' b':ℤ,
      (a':ZMod (p^n))=a→(b':ZMod (p^n))=b→
      ∃ s:KP,s≠0∧∃ P:Fin 5→ZP,
        D5RayFirstAxisRoute.Good (fun i=>PadicInt.toZMod (P i)) ∧
        ∀ i,(YInt x y w l z a' b' i:KP)=s*(P i:KP):=by
  obtain ⟨g,U,V,A,B,hg,hU,hV,hUV⟩:=pair_gcd (x+y) (w+l) hu
  have hPu:PadicInt.toZMod (x:ZP)≠0∨PadicInt.toZMod (y:ZP)≠0∨PadicInt.toZMod (w:ZP)≠0∨PadicInt.toZMod (l:ZP)≠0∨PadicInt.toZMod (z:ZP)≠0:=by
    obtain ⟨i,hi⟩:=primitive_has_unit (p:=p) ![x,y,w,l,z] c hPrim
    have H:=isUnit_iff_ne_zero.mp (hi.map PadicInt.toZMod)
    fin_cases i <;> simp at H ⊢ <;> tauto
  obtain ⟨a,b,n,H⟩:=first_prepared_open (p:=p) (x:ZP) (y:ZP) (w:ZP) (l:ZP) (z:ZP)
    (all_first_S (x:ZP) (y:ZP) (w:ZP) (l:ZP) (z:ZP) (U:ZP) (V:ZP) (g:ZP)
      (by exact_mod_cast hU) (by exact_mod_cast hV) (by simpa using (Int.cast_ne_zero.mpr hg : (g:KP)≠0))
      (by simpa only [Int.cast_add,PadicInt.coe_intCast] using (Int.cast_ne_zero.mpr hu : ((x+y:ℤ):KP)≠0)) (by simpa only [Int.cast_add,PadicInt.coe_intCast] using (Int.cast_ne_zero.mpr hv : ((w+l:ℤ):KP)≠0)) (units_from_bezout p U V A B hUV)
      (by exact_mod_cast hC) hPu (by simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,PadicInt.coe_intCast] using (Int.cast_ne_zero.mpr hK : (((x+y)*(x-y)^2+(w+l)*(w-l)^2:ℤ):KP)≠0)) h2 h3)
  letI : NeZero (p^n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨(PadicInt.toZModPow n a).val,(PadicInt.toZModPow n b).val,n,?_⟩
  intro a' b' hA hB
  have ha:PadicInt.toZModPow n (a':ZP)=PadicInt.toZModPow n a:=by
    rw [map_intCast,hA,ZMod.natCast_zmod_val]
  have hb:PadicInt.toZModPow n (b':ZP)=PadicInt.toZModPow n b:=by
    rw [map_intCast,hB,ZMod.natCast_zmod_val]
  obtain ⟨s,hs,P,hG,hP⟩:=H (a':ZP) (b':ZP) ha hb
  refine ⟨s,hs,P,hG,?_⟩
  intro i
  have E:=congrFun (D5RayFirstGCDActual.map_scaled (Int.castRingHom KP) (x+y) (w+l) x y w l z a' b') i
  simp only [map_add] at E
  exact E.trans (hP i)
#print axioms actual_integer_box
end D5RayFirstIntegerBox
