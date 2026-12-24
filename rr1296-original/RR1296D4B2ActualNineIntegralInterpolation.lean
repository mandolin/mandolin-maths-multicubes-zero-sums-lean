import RR1296D4B2ActualNumberFieldGammaGeom
import RR1296D4B2ActualNineInterpolationSupply
namespace RR1296D4B2ActualNineIntegralInterpolation
open Polynomial D6FormalActualPorts RR1296D4B2ActualNineInterpolationSupply
set_option maxHeartbeats 1000000
lemma pref_degree_lt (a:ℕ→ℤ)(n:ℕ):(pref a n).degree < n:=by
 rw [degree_lt_iff_coeff_zero]
 intro k hk
 rw [pref_coeff,if_neg (not_lt.mpr hk)]
lemma pref_int_map (p:ℕ)[Fact p.Prime](P:(ZMod p)[X])(n:ℕ):
 ∃a:ℕ→ℤ,(pref a n).map (Int.castRingHom (ZMod p))=pref P.coeff n:=by
 choose a ha using fun k:ℕ=>ZMod.intCast_surjective (P.coeff k)
 refine ⟨a,?_⟩
 ext k
 rw [coeff_map,pref_coeff,pref_coeff]
 by_cases hk:k<n
 · rw [if_pos hk,if_pos hk];exact ha k
 · rw [if_neg hk,if_neg hk,map_zero]
lemma integral_nine_interpolation (p:ℕ)[Fact p.Prime](x y:Fin 9→ZMod p)(hx:Function.Injective x):
 ∃D Y:ℤ[X],D.Monic∧D.natDegree=9∧Y.natDegree<9∧
 (∀j,(D.map (Int.castRingHom (ZMod p))).eval (x j)=0)∧
 (∀j,(Y.map (Int.castRingHom (ZMod p))).eval (x j)=y j):=by
 obtain ⟨Hm,Hn,_,HY,hDr,hYr⟩:=actual_nine_interpolation x y hx
 obtain ⟨a,Ha⟩:=pref_int_map p (nineD x) 9
 obtain ⟨b,Hb⟩:=pref_int_map p (nineZ x y) 9
 let D:ℤ[X]:=X^9+pref a 9
 let Y:=pref b 9
 have HDm:D.Monic:=monic_X_pow_add (pref_degree_lt a 9)
 have HDn:D.natDegree=9:=by
  unfold D
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow];exact pref_degree_lt a 9),natDegree_X_pow]
 have HYn:Y.natDegree<9:=by
  by_cases H:Y=0
  · rw [H,natDegree_zero];decide
  · have h:=pref_degree_lt b 9
    change Y.degree<9 at h
    rw [degree_eq_natDegree H] at h
    exact_mod_cast h
 have HD:D.map (Int.castRingHom (ZMod p))=nineD x:=by
  unfold D
  rw [Polynomial.map_add,Polynomial.map_pow,map_X,Ha]
  exact (add_comm _ _).trans (D6PhysicalMovingInputs.monic_rejoin (nineD x) 9 Hm Hn).symm
 have HYY:Y.map (Int.castRingHom (ZMod p))=nineZ x y:=by
  unfold Y;rw [Hb]
  ext k
  rw [pref_coeff]
  by_cases hk:k<9
  · rw [if_pos hk]
  · rw [if_neg hk,coeff_eq_zero_of_natDegree_lt (by omega)]
 exact ⟨D,Y,HDm,HDn,HYn,by rw [HD];exact hDr,by rw [HYY];exact hYr⟩
#print axioms integral_nine_interpolation
end RR1296D4B2ActualNineIntegralInterpolation

