import Mathlib.Data.Int.GCD
import D5RayFirstGlobalWitness
namespace D5RayNormalizeFive

/-- Actual common integer gcd extraction and integer Bézout certificate;
    no normalized target chosen independently. -/
theorem normalize_five (Y:Fin 5→ℤ)(hn:∃ i,Y i≠0):
    ∃ d:ℤ,0<d∧∃ Q c:Fin 5→ℤ,(∀ i,Y i=d*Q i)∧∑ i,c i*Q i=1:=by
  let a:=Y 0
  let b:=Y 1
  let c:=Y 2
  let e:=Y 3
  let f:=Y 4
  let g1:ℤ:=Int.gcd a b
  let g2:ℤ:=Int.gcd g1 c
  let g3:ℤ:=Int.gcd g2 e
  let d:ℤ:=Int.gcd g3 f
  have H1:g1=a*Int.gcdA a b+b*Int.gcdB a b:=Int.gcd_eq_gcd_ab a b
  have H2:g2=g1*Int.gcdA g1 c+c*Int.gcdB g1 c:=Int.gcd_eq_gcd_ab g1 c
  have H3:g3=g2*Int.gcdA g2 e+e*Int.gcdB g2 e:=Int.gcd_eq_gcd_ab g2 e
  have H4:d=g3*Int.gcdA g3 f+f*Int.gcdB g3 f:=Int.gcd_eq_gcd_ab g3 f
  have hg32:d∣g3:=Int.gcd_dvd_left g3 f
  have hg21:g3∣g2:=Int.gcd_dvd_left g2 e
  have hg10:g2∣g1:=Int.gcd_dvd_left g1 c
  have Ha:d∣a:=hg32.trans (hg21.trans (hg10.trans (Int.gcd_dvd_left a b)))
  have Hb:d∣b:=hg32.trans (hg21.trans (hg10.trans (Int.gcd_dvd_right a b)))
  have Hc:d∣c:=hg32.trans (hg21.trans (Int.gcd_dvd_right g1 c))
  have He:d∣e:=hg32.trans (Int.gcd_dvd_right g2 e)
  have Hf:d∣f:=Int.gcd_dvd_right g3 f
  have Hdiv:∀ i,d∣Y i:=by
    intro i
    fin_cases i <;> assumption
  have hd:d≠0:=by
    obtain ⟨i,hi⟩:=hn
    intro E
    have H:=Hdiv i
    rw [E,zero_dvd_iff] at H
    exact hi H
  have hdpos:0<d:=lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hd)
  choose Q hQ using Hdiv
  let C:Fin 5→ℤ:=![Int.gcdA g3 f*Int.gcdA g2 e*Int.gcdA g1 c*Int.gcdA a b,
    Int.gcdA g3 f*Int.gcdA g2 e*Int.gcdA g1 c*Int.gcdB a b,
    Int.gcdA g3 f*Int.gcdA g2 e*Int.gcdB g1 c,
    Int.gcdA g3 f*Int.gcdB g2 e,Int.gcdB g3 f]
  have HH:∑ i,C i*Y i=d:=by
    simp [C,Fin.sum_univ_succ,a,b,c,e,f]
    rw [H4,H3,H2,H1]
    ring
  refine ⟨d,hdpos,Q,C,hQ,?_⟩
  apply mul_left_cancel₀ hd
  have HS:d*(∑ i,C i*Q i)=∑ i,C i*Y i:=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hQ i];ring
  rw [HS,HH,mul_one]
#print axioms normalize_five
end D5RayNormalizeFive
