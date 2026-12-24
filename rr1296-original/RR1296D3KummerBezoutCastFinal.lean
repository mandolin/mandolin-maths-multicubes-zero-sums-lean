import RR1296D3KummerBezoutAllCoeff

namespace RR1296D3KummerBezout

set_option linter.unusedSectionVars false
section
variable {K : Type} [Zero K] [Add K] [Mul K]
variable (f : Nat → K)
variable (h0 : f 0 = 0)
variable (ha : ∀ a b, f (a+b) = f a + f b)
variable (hm : ∀ a b, f (a*b) = f a * f b)
variable (hzeroMul : ∀ a : K, 0*a=0)
variable (haddZero : ∀ a : K, a+0=a)

include h0 ha in
theorem sum_cast (l : List Nat) : f l.sum = (l.map f).sum := by
 induction l with
 | nil => simpa using h0
 | cons x l ih => simp only [List.sum_cons,List.map_cons,ha,ih]

include ha hm hzeroMul haddZero in
theorem cast_remainder (p a : Nat) (hp : f p=0) : f (a%p) = f a := by
 calc
  f (a%p) = f (a%p)+f p*f (a/p) := by rw [hp,hzeroMul,haddZero]
  _ = f (a%p+p*(a/p)) := by rw [ha,hm]
  _ = f a := congrArg f (Nat.mod_add_div a p)

def mappedMulCoef (l r : List Nat) (n : Nat) : K :=
  ((List.range (n+1)).map (fun j => f (coef l j) * f (coef r (n-j)))).sum

include h0 ha hm in
theorem mulCoef_cast (l r : List Nat) (n : Nat) :
 f (mulCoef l r n) = mappedMulCoef f l r n := by
 unfold mulCoef mappedMulCoef
 rw [sum_cast f h0 ha, List.map_map]
 simp only [Function.comp_def,hm]

include h0 ha hm hzeroMul haddZero in
theorem actual_Bezout_coefficient_cast (i n : Nat) (hi:i<8)
 (hp : f 100049=0) :
 let c := entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 mappedMulCoef f c.a c.d n + mappedMulCoef f c.b c.q n =
 f (if n=0 then 1 else 0) := by
 dsimp only
 let c := entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 change mappedMulCoef f c.a c.d n + mappedMulCoef f c.b c.q n =
  f (if n=0 then 1 else 0)
 have hc := actual_all_coefficients i n hi
 change (mulCoef c.a c.d n + mulCoef c.b c.q n) % 100049 = _ at hc
 rw [← mulCoef_cast f h0 ha hm, ← mulCoef_cast f h0 ha hm, ← ha, ← cast_remainder f ha hm hzeroMul haddZero 100049 _ hp, hc]

end
#print axioms sum_cast
#print axioms cast_remainder
#print axioms mulCoef_cast
#print axioms actual_Bezout_coefficient_cast
end RR1296D3KummerBezout

