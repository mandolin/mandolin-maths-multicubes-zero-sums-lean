import D6SourceSevenUnit3Map
set_option linter.all false
namespace AtlasD6SevenActual
open MvPolynomial
variable {R:Type*}[CommRing R]
def faceSeedRow (b:Fin 8→R):Fin 5→R:=faceSeed (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
def small3Row (b:Fin 8→R)(m:R):Fin 5→R:=small3 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) m
lemma faceSeedRow_3small (b:Fin 8→R)(m:R)(hm:b 6*b 6+b 0*b 1*(b 7*b 7)=3*m):
 faceSeedRow b=fun j=>3^4*small3Row b m j:=by
 exact faceSeed_3small _ _ _ _ _ _ _ _ _ (by simpa only [mul_assoc] using hm)
lemma small3_coeff_lift {σ:Type*}(b:Fin 8→MvPolynomial σ ℤ)(m:MvPolynomial σ ℤ)
 (hm:b 6*b 6+b 0*b 1*(b 7*b 7)=3*m)(k:Fin 5)
 (hz:modP 3 (small3Row b m k)=0):
 C ((3:ℤ)^5)∣faceSeedRow b k:=by
 rw [faceSeedRow_3small b m hm]
 have hd:C (3:ℤ)∣small3Row b m k:=(coeff_prime_dvd 3 _).2 hz
 rcases hd with ⟨q,hq⟩
 change C ((3:ℤ)^5) ∣ 3^4*small3Row b m k
 rw [hq,map_pow]
 refine ⟨q,?_⟩
 simp [pow_succ,mul_assoc]
lemma map_small3Row {T:Type*}[CommRing T](f:R→+*T)(b:Fin 8→R)(m:R)(k:Fin 5):
 f (small3Row b m k)=small3Row (fun j=>f (b j)) (f m) k:=by
 unfold small3Row
 exact map_small3 _ _ _ _ _ _ _ _ _ _ _
#print axioms small3_coeff_lift
#print axioms map_small3Row
end AtlasD6SevenActual

