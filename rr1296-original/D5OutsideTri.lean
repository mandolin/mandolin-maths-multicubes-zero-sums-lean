import D5OutsideIntegral
namespace D5OutsideTri
open QuadraticAlgebra D5SixNormBridge D5PhasePolynomial D5PhaseVector D5NormDivisibility D5OutsideIntegral
variable {p:ℕ}[Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "S" => PadicInt.subring p

def it (A:K)(w:Tri A):Prop :=∀ i,iq A (w i)

theorem it_mul (d A:K)(hd:d∈S)(hA:A∈S)(a b:Tri A)(ha:it A a)(hb:it A b):it A (triMul d A a b):=by
  intro i
  have hD:=iq_C A d hd
  fin_cases i
  · exact iq_add A _ _ (iq_mul A hA _ _ (ha 0) (hb 0))
      (iq_mul A hA _ _ hD (iq_add A _ _ (iq_mul A hA _ _ (ha 1) (hb 2)) (iq_mul A hA _ _ (ha 2) (hb 1))))
  · exact iq_add A _ _ (iq_add A _ _ (iq_mul A hA _ _ (ha 0) (hb 1)) (iq_mul A hA _ _ (ha 1) (hb 0)))
      (iq_mul A hA _ _ (iq_mul A hA _ _ hD (ha 2)) (hb 2))
  · exact iq_add A _ _ (iq_add A _ _ (iq_mul A hA _ _ (ha 0) (hb 2)) (iq_mul A hA _ _ (ha 1) (hb 1)))
      (iq_mul A hA _ _ (ha 2) (hb 0))

theorem it_adj (d A:K)(hd:d∈S)(hA:A∈S)(a:Tri A)(ha:it A a):it A (triAdj d A a):=by
  intro i
  have hD:=iq_C A d hd
  fin_cases i
  · exact iq_sub A _ _ (iq_pow A hA _ (ha 0) 2) (iq_mul A hA _ _ (iq_mul A hA _ _ hD (ha 1)) (ha 2))
  · exact iq_sub A _ _ (iq_mul A hA _ _ hD (iq_pow A hA _ (ha 2) 2)) (iq_mul A hA _ _ (ha 0) (ha 1))
  · exact iq_sub A _ _ (iq_pow A hA _ (ha 1) 2) (iq_mul A hA _ _ (ha 0) (ha 2))

theorem it_star (A:K)(a:Tri A)(ha:it A a):it A (triStar A a):=fun i=>iq_star A _ (ha i)

theorem it_scale (A:K)(hA:A∈S)(q:Q A)(hq:iq A q)(a:Tri A)(ha:it A a):it A (triScale A q a):=fun i=>iq_mul A hA _ _ hq (ha i)

theorem it_input (A:K)(x:Fin 6→K)(hx:∀ i,x i∈S):it A (inputTri A x):=by
  intro i
  fin_cases i
  · exact ⟨hx 0,hx 3⟩
  · exact ⟨hx 1,hx 4⟩
  · exact ⟨hx 2,hx 5⟩

theorem it_norm (d A:K)(hd:d∈S)(hA:A∈S)(a:Tri A)(ha:it A a):iq A (triNorm d A a):=by
  unfold triNorm N
  have hD:=iq_C A d hd
  first
  | exact iq_sub A _ _ (iq_add A _ _ (iq_add A _ _ (iq_pow A hA _ (ha 0) 3) (iq_mul A hA _ _ hD (iq_pow A hA _ (ha 1) 3))) (iq_mul A hA _ _ (iq_pow A hA _ hD 2) (iq_pow A hA _ (ha 2) 3))) (iq_mul A hA _ _ (iq_mul A hA _ _ (iq_mul A hA _ _ (iq_mul A hA _ _ (iq_C A 3 (by have h1:(1:K)∈S:=(PadicInt.subring p).one_mem; have h2:((1:K)+1+1)∈S:=(PadicInt.subring p).add_mem ((PadicInt.subring p).add_mem h1 h1) h1; convert h2 using 1 <;> norm_num)) hD) (ha 0)) (ha 1)) (ha 2))

#print axioms it_mul
#print axioms it_adj
#print axioms it_norm
end D5OutsideTri

