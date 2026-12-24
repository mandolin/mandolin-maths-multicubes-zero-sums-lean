import RR1296D4B2GeneralIntegralBasisScale
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Rat.Lemmas
namespace RR1296D4B2ActualLCMScale
variable {n:Nat}
set_option maxHeartbeats 1000000
def sourceLCM (B:Fin n→Fin 24→Fin 6→ℚ)(W:Fin n→Nat)(k:Fin 24):Nat:=
 Finset.univ.lcm (fun jm:Fin n×Fin 6=>(B jm.1 k jm.2/(W jm.1:ℚ)).den)
lemma sourceLCM_ne_zero (B:Fin n→Fin 24→Fin 6→ℚ)(W:Fin n→Nat)(k:Fin 24):
 sourceLCM B W k≠0:=by
 apply (Finset.lcm_ne_zero_iff).mpr
 intro jm h
 exact Rat.den_ne_zero _
lemma sourceLCM_dvd (B:Fin n→Fin 24→Fin 6→ℚ)(W:Fin n→Nat)(j:Fin n)(k:Fin 24)(m:Fin 6):
 (B j k m/(W j:ℚ)).den∣sourceLCM B W k:=by
 exact (Finset.lcm_dvd_iff.mp (dvd_refl (sourceLCM B W k))) (j,m) (Finset.mem_univ _)
lemma denominator_clear_exact (x:ℚ)(d:Nat)(hd:x.den∣d):
 ∃z:Int,(z:ℚ)=x*(d:ℚ):=by
 obtain ⟨e,he⟩:=hd
 refine ⟨x.num*(e:Int),?_⟩
 nth_rw 1 [he]
 rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
 have H:(x.den:ℚ)≠0:=by exact_mod_cast x.den_ne_zero
 calc
   (x.num:ℚ)*(e:ℚ)=(x*(x.den:ℚ))*(e:ℚ):=by
     have hh:=Rat.num_div_den x
     rw [div_eq_iff H] at hh
     rw [hh]
   _=x*((x.den:ℚ)*(e:ℚ)):=by ring
lemma sourceLCM_integral (B:Fin n→Fin 24→Fin 6→ℚ)(W:Fin n→Nat)(j:Fin n)(k:Fin 24)(m:Fin 6):
 ∃z:Int,(z:ℚ)=B j k m/(W j:ℚ)*(sourceLCM B W k:ℚ):=
 denominator_clear_exact _ _ (sourceLCM_dvd B W j k m)
#print axioms sourceLCM_ne_zero
#print axioms sourceLCM_integral
end RR1296D4B2ActualLCMScale
