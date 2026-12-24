import D5AtlasRawSeedQuadratic
namespace D5AtlasRawSeedLinear
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawSeedQuadratic
variable {K:Type*}[Field K][CharZero K]
def lin (l x:Fin 5→K):K:=l 0*x 0+l 1*x 1+l 2*x 2+l 3*x 3+l 4*x 4
def secCoef (l P:Fin 5→K):Fin 15→K:=![lin l P*P 0 - P 0^2*l 0,-(P 0^2*l 1+P 1^2*l 0),-(P 0^2*l 2+P 2^2*l 0),-(P 0^2*l 3+P 3^2*l 0),-(P 0^2*l 4+P 4^2*l 0),lin l P*P 1 - P 1^2*l 1,-(P 1^2*l 2+P 2^2*l 1),-(P 1^2*l 3+P 3^2*l 1),-(P 1^2*l 4+P 4^2*l 1),lin l P*P 2 - P 2^2*l 2,-(P 2^2*l 3+P 3^2*l 2),-(P 2^2*l 4+P 4^2*l 2),lin l P*P 3 - P 3^2*l 3,-(P 3^2*l 4+P 4^2*l 3),lin l P*P 4 - P 4^2*l 4]
theorem secant_linear (l P Q:Fin 5→K):lin l (secant Q P)=qform (secCoef l P) Q:=by
  simp [lin,secant,polar,qform,secCoef];ring
theorem diagonal (l P:Fin 5→K)(H:∀ k,secCoef l P k=0)(i:Fin 5):lin l P*P i-P i^2*l i=0:=by
  fin_cases i
  · simpa [secCoef] using H 0
  · simpa [secCoef] using H 5
  · simpa [secCoef] using H 9
  · simpa [secCoef] using H 12
  · simpa [secCoef] using H 14
theorem offdiag (l P:Fin 5→K)(H:∀ k,secCoef l P k=0)(i j:Fin 5)(h:i≠j):P i^2*l j+P j^2*l i=0:=by
  fin_cases i <;> fin_cases j
  · exact False.elim (h rfl)
  · change P 0^2*l 1+P 1^2*l 0=0
    have E:=H 1; simp [secCoef] at E; linear_combination -E
  · change P 0^2*l 2+P 2^2*l 0=0
    have E:=H 2; simp [secCoef] at E; linear_combination -E
  · change P 0^2*l 3+P 3^2*l 0=0
    have E:=H 3; simp [secCoef] at E; linear_combination -E
  · change P 0^2*l 4+P 4^2*l 0=0
    have E:=H 4; simp [secCoef] at E; linear_combination -E
  · change P 1^2*l 0+P 0^2*l 1=0
    have E:=H 1; simp [secCoef] at E; linear_combination -E
  · exact False.elim (h rfl)
  · change P 1^2*l 2+P 2^2*l 1=0
    have E:=H 6; simp [secCoef] at E; linear_combination -E
  · change P 1^2*l 3+P 3^2*l 1=0
    have E:=H 7; simp [secCoef] at E; linear_combination -E
  · change P 1^2*l 4+P 4^2*l 1=0
    have E:=H 8; simp [secCoef] at E; linear_combination -E
  · change P 2^2*l 0+P 0^2*l 2=0
    have E:=H 2; simp [secCoef] at E; linear_combination -E
  · change P 2^2*l 1+P 1^2*l 2=0
    have E:=H 6; simp [secCoef] at E; linear_combination -E
  · exact False.elim (h rfl)
  · change P 2^2*l 3+P 3^2*l 2=0
    have E:=H 10; simp [secCoef] at E; linear_combination -E
  · change P 2^2*l 4+P 4^2*l 2=0
    have E:=H 11; simp [secCoef] at E; linear_combination -E
  · change P 3^2*l 0+P 0^2*l 3=0
    have E:=H 3; simp [secCoef] at E; linear_combination -E
  · change P 3^2*l 1+P 1^2*l 3=0
    have E:=H 7; simp [secCoef] at E; linear_combination -E
  · change P 3^2*l 2+P 2^2*l 3=0
    have E:=H 10; simp [secCoef] at E; linear_combination -E
  · exact False.elim (h rfl)
  · change P 3^2*l 4+P 4^2*l 3=0
    have E:=H 13; simp [secCoef] at E; linear_combination -E
  · change P 4^2*l 0+P 0^2*l 4=0
    have E:=H 4; simp [secCoef] at E; linear_combination -E
  · change P 4^2*l 1+P 1^2*l 4=0
    have E:=H 8; simp [secCoef] at E; linear_combination -E
  · change P 4^2*l 2+P 2^2*l 4=0
    have E:=H 11; simp [secCoef] at E; linear_combination -E
  · change P 4^2*l 3+P 3^2*l 4=0
    have E:=H 13; simp [secCoef] at E; linear_combination -E
  · exact False.elim (h rfl)
theorem square_zero {a:K}(h:a^2=0):a=0:=by
  by_contra hn
  exact pow_ne_zero _ hn h
theorem two_support (l P:Fin 5→K)(i j:Fin 5)(hij:i≠j)(hi:l i≠0)(hj:l j≠0)(hrest:∀ k,k≠i→k≠j→l k=0)(hP:∃ k,P k≠0):∃ c r w:K,lin l (secant (Sraw c r w) P)≠0:=by
  by_contra! H
  have E:=quad_test (secCoef l P) (fun c r w=>by rw [←secant_linear];exact H c r w)
  have HP (k:Fin 5)(hki:k≠i)(hkj:k≠j):P k=0:=by
    have J:=offdiag l P E k i hki
    rw [hrest k hki hkj,mul_zero,add_zero] at J
    exact square_zero ((mul_eq_zero.mp J).resolve_right hi)
  have L:lin l P=l i*P i+l j*P j:=by
    have hsum:lin l P=∑ k:Fin 5,l k*P k:=by simp [lin,Fin.sum_univ_succ,add_assoc]
    rw [hsum]
    classical
    have E:(∑ k ∈ ({i,j}:Finset (Fin 5)),l k*P k)=∑ k:Fin 5,l k*P k:=by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have N:k≠i∧k≠j:=by simpa using hk
      rw [hrest k N.1 N.2,zero_mul]
    rw [←E,Finset.sum_pair hij]
  have D:=diagonal l P E i
  rw [L] at D
  have M:l j*P i*P j=0:=by linear_combination D
  have O:=offdiag l P E i j hij
  obtain ⟨k,hk⟩:=hP
  have Hpi:P i=0:=by
    rcases mul_eq_zero.mp M with Z|Z
    · exact (mul_eq_zero.mp Z).resolve_left hj
    · rw [Z,zero_pow (by decide:2≠0),zero_mul,add_zero] at O
      exact square_zero ((mul_eq_zero.mp O).resolve_right hj)
  have Hpj:P j=0:=by
    rw [Hpi,zero_pow (by decide:2≠0),zero_mul,zero_add] at O
    exact square_zero ((mul_eq_zero.mp O).resolve_right hi)
  by_cases hki:k=i
  · exact hk (hki.symm ▸ Hpi)
  by_cases hkj:k=j
  · exact hk (hkj.symm ▸ Hpj)
  exact hk (HP k hki hkj)
#print axioms secant_linear
#print axioms diagonal
#print axioms offdiag
#print axioms two_support
end D5AtlasRawSeedLinear


