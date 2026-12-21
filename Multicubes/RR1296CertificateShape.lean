import Multicubes.RR1296InverseCase0008
import Multicubes.RR1296InverseCase0009
import Multicubes.RR1296InverseCase0010
import Multicubes.RR1296InverseCase0011
import Multicubes.RR1296InverseCase0012
import Multicubes.RR1296InverseCase0013
import Multicubes.RR1296InverseCase0014
import Multicubes.RR1296InverseCase0015
import Multicubes.RR1296InverseCase0016
import Multicubes.RR1296InverseCase0017
import Multicubes.RR1296InverseCase0018
import Multicubes.RR1296InverseCase0019
import Multicubes.RR1296InverseCase0020
import Multicubes.RR1296InverseCase0021
import Multicubes.RR1296InverseCase0022
import Multicubes.RR1296InverseCase0023
import Multicubes.RR1296InverseCase0001
import Multicubes.RR1296InverseCase0002
import Multicubes.RR1296InverseCase0003
import Multicubes.RR1296InverseCase0004
import Multicubes.RR1296InverseCase0005
import Multicubes.RR1296InverseCase0006
import Multicubes.RR1296InverseCase0007
import Multicubes.RR1296Dimensions
import Multicubes.RR1296InverseCase0000
namespace Multicubes
def rrColumnCount (n : ℕ) := 3*n-3
def rrRowCount (n : ℕ) := 3*n-9
def rrBlockRows : List ℕ := [3,3,6,6,2,4,8,8,2]
theorem rr_master_rows : rrBlockRows.sum = 42 := by decide
theorem rr_master_cols : rrColumnCount 23 = 66 := by decide
theorem rr_first_free_columns :
    ([18,19,20,21,22,23] : List ℕ).Nodup ∧
    ([18,19,20,21,22,23] : List ℕ).all (fun j => j < rrColumnCount 9) = true := by decide
theorem rr_last_free_columns :
    ([60,61,62,63,64,65] : List ℕ).Nodup ∧
    ([60,61,62,63,64,65] : List ℕ).all (fun j => j < rrColumnCount 23) = true := by decide

/-- Original Python mp(n): b-major, then ascending a. -/
def rrMonomials (n : ℕ) : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun b => (List.range (n - 2*b + 1)).map fun a => (a,b)

def rrInfinityMonomials (n : ℕ) : List (ℕ × ℕ) :=
  (rrMonomials n).map fun (a,b) => (a + 23 - n,b)

theorem rrMasterMonomials_count : (rrMonomials 23).length = 66 := by decide

theorem rrMonomials_range_count :
    ∀ n : Fin 15, (rrMonomials (n.val+9)).length = rrColumnCount (n.val+9) := by decide

theorem rrInfinityMonomials_master :
    ∀ n : Fin 15, (rrInfinityMonomials (n.val+9)).all
      (fun m => (rrMonomials 23).contains m) = true := by decide

theorem rrFiniteMonomials_master :
    ∀ n : Fin 15, (rrMonomials (n.val+9)).all
      (fun m => (rrMonomials 23).contains m) = true := by decide


/-- Fixed blocks 0,1,4,5,8 from the original fixed() construction.
    The parameter u represents the cube root of two. -/
def rrSimpleJet {K : Type*} [Field K] (u : K)
    (g h a b : ℕ) : K :=
  if g = 0 then
    if a = h then (-u / 2)^b else 0
  else if g = 1 then
    if 23-a-2*b = h then (u / 2)^b else 0
  else if g = 4 then
    if b = h then (-1)^a else 0
  else if g = 5 then
    if b = h/2 then
      if a%3 = h%2 then 1 else if a%3 = 2 then -1 else 0
    else 0
  else if g = 8 then
    if b = h then 1 else 0
  else 0

def rrSimpleJetBlock {K : Type*} [Field K] (u : K) (g : Fin 9) :
    Matrix (Fin (rrBlockRows.getD g.val 0)) (Fin 66) K :=
  fun h j =>
    let m := (rrMonomials 23).getD j.val (0,0)
    rrSimpleJet u g.val h.val m.1 m.2

theorem rrSimpleJet_origin {K : Type*} [Field K] (u : K) :
    rrSimpleJet u 0 0 0 2 = (u / 2)^2 := by
  simp [rrSimpleJet]
  ring

theorem rrSimpleJet_branch_test :
    rrSimpleJet (2 : ℚ) 5 1 2 0 = -1 := by decide


open Polynomial in
noncomputable def rrWeierstrassJet {K : Type*} [Field K] (u i : K)
    (g h a b : ℕ) : K :=
  let c := u^2*i/2
  let D : Polynomial K := if g = 2 then X^2 - C (c^2)
    else X^2 + C c * X + C (c^2)
  let e := (a+b)/3
  if h/2 = (a+b)%3 then
    2^e * (Polynomial.modByMonic (X^(3*e+b)) D).coeff (h%2)
  else 0

open Polynomial in
noncomputable def rrQuarticJet {K : Type*} [Field K] (u : K)
    (g h a b : ℕ) : K :=
  let m : K := if g = 6 then 1 else -1
  let D : Polynomial K := X^4 + C (m^3*(u+u^2))*X^3 +
    C (m^2*(2+u+u^2/2))*X^2 + C (m*(1+u+u^2/2))*X + C (u^2/2)
  let Z : Polynomial K := C (-1-u/2-u^2/2) +
    C (m*(-2-3*u/2-u^2))*X +
    C (m^2*(-1-3*u/2-u^2))*X^2 +
    C (m^3*(-1-u^2/2))*X^3
  if h < 4 then
    (Polynomial.modByMonic (X^a*Z^b) D).coeff h
  else
    (2*(a : K)) * (Polynomial.modByMonic (X^(a-1)*Z^(b+2)) D).coeff (h-4) +
    (b : K) * (Polynomial.modByMonic (X^(a+5)*Z^(b-1)) D).coeff (h-4)

/-- All nine fixed blocks, before clearing row denominators. -/
noncomputable def rrFixedJet {K : Type*} [Field K] (u i : K)
    (g h a b : ℕ) : K :=
  if g = 2 ∨ g = 3 then rrWeierstrassJet u i g h a b
  else if g = 6 ∨ g = 7 then rrQuarticJet u g h a b
  else rrSimpleJet u g h a b

noncomputable def rrFixedJetBlock {K : Type*} [Field K] (u i : K) (g : Fin 9) :
    Matrix (Fin (rrBlockRows.getD g.val 0)) (Fin 66) K :=
  fun h j =>
    let m := (rrMonomials 23).getD j.val (0,0)
    rrFixedJet u i g.val h.val m.1 m.2


/-- The four variable-point divisors from the original variable() routine,
    with leading coefficients normalized to one. -/

noncomputable def rrVariableDivisor {K : Type*} [Field K]
    (y : Fin 4 → K) (g : Fin 4) : Polynomial K :=
  if g.val = 0 then Polynomial.X^3 + Polynomial.C (y 0)
  else if g.val = 1 then Polynomial.X^3 + Polynomial.C ((y 1)⁻¹)
  else if g.val = 2 then Polynomial.X^6 + Polynomial.C (2*y 2)*Polynomial.X^3 + 1
  else Polynomial.X^6 + Polynomial.C ((2-y 3)/(2+y 3))

def rrVariableRows : Fin 4 → ℕ := ![3,3,6,6]

theorem rrVariableRows_count : (∑ g : Fin 4, rrVariableRows g) = 18 := by decide

open Polynomial in
noncomputable def rrVariableJet {K : Type*} [Field K]
    (y : Fin 4 → K) (z : Fin 4 → Polynomial K)
    (g : Fin 4) (h a b : ℕ) : K :=
  (Polynomial.modByMonic (X^a * (z g)^b) (rrVariableDivisor y g)).coeff h

open Polynomial in
theorem rrVariableDivisor_monic {K : Type*} [Field K]
    (y : Fin 4 → K) (g : Fin 4) :
    (rrVariableDivisor y g).Monic := by
  fin_cases g <;> simp [rrVariableDivisor] <;> monicity <;> norm_num


/-- The curve polynomial (s^6-1)/4 used by the original variable routine. -/
noncomputable def rrBottom {K : Type*} [Field K] : Polynomial K :=
  Polynomial.C (1/4 : K) * (Polynomial.X^6 - 1)

/-- Explicit inverse of s² modulo s⁶ + c*s³ + d, when d is nonzero. -/
noncomputable def rrInverseXsq {K : Type*} [Field K] (c d : K) : Polynomial K :=
  Polynomial.C (-d⁻¹) * (Polynomial.X^4 + Polynomial.C c * Polynomial.X)

noncomputable def rrVariableZ {K : Type*} [Field K]
    (x y : Fin 4 → K) (g : Fin 4) : Polynomial K :=
  if g.val = 0 then Polynomial.C (x 0)
  else if g.val = 1 then Polynomial.C (-x 1) * Polynomial.X^2
  else
    let c : K := if g.val = 2 then 2*y 2 else 0
    let d : K := if g.val = 2 then 1 else (2-y 3)/(2+y 3)
    let k : K := if g.val = 2 then (x 2)⁻¹ else x 3
    Polynomial.modByMonic (Polynomial.C k * rrBottom * rrInverseXsq c d)
      (rrVariableDivisor y g)

theorem rrInverseXsq_identity {K : Type*} [Field K] (c d : K) (hd : d ≠ 0) :
    Polynomial.X^2 * rrInverseXsq c d - 1 =
      Polynomial.C (-d⁻¹) * (Polynomial.X^6 + Polynomial.C c * Polynomial.X^3 + Polynomial.C d) := by
  have h : (-d⁻¹)*d = (-1 : K) := by rw [neg_mul, inv_mul_cancel₀ hd]
  unfold rrInverseXsq
  rw [mul_add, mul_add, mul_add, ← map_mul, h]
  simp only [map_neg, map_one]
  ring


/-- Row selection in the original all_charts routine, including the residual
    infinity-independent branch block and all eighteen variable rows. -/
def rrFixedSteps : Fin 9 → ℕ := ![3,3,6,6,1,2,4,4,1]

def rrSelectedRows (b : RRLabel) (g : Fin 9) : ℕ :=
  if h : g.val < 4 then rrFixedSteps g * (b.1 ⟨g.val,h⟩).val
  else if h : g.val < 8 then
    rrFixedSteps g * (b.2 ⟨g.val-4,by omega⟩).val
  else rrL b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrSelectedRows_bound :
    ∀ b : RRLabel, ∀ g : Fin 9,
      rrSelectedRows b g ≤ rrBlockRows.getD g.val 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrSelectedRows_total :
    ∀ b : RRLabel,
      (∑ g : Fin 9, rrSelectedRows b g) + 18 = rrRowCount (rrN b) := by decide

/-- Use the infinity shift only for the second fixed block. -/
noncomputable def rrChartFixedEntry {K : Type*} [Field K] (u i : K)
    (n : ℕ) (g : Fin 9) (h a b : ℕ) : K :=
  rrFixedJet u i g.val h (if g.val = 1 then a+23-n else a) b


/-- Ordered row descriptors: fixed blocks first, then the four variable blocks. -/
def rrChartRows (b : RRLabel) : List (ℕ × ℕ) :=
  ((List.finRange 9).flatMap fun g =>
    (List.range (rrSelectedRows b g)).map fun h => (g.val,h)) ++
  ((List.finRange 4).flatMap fun g =>
    (List.range (rrVariableRows g)).map fun h => (9+g.val,h))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrChartRows_length :
    ∀ b : RRLabel, (rrChartRows b).length = rrRowCount (rrN b) := by decide

/-- Actual chart entry, with the same row and column ordering as all_charts. -/
noncomputable def rrChartEntry {K : Type*} [Field K] (u i : K)
    (x y : Fin 4 → K) (n : ℕ) (r m : ℕ × ℕ) : K :=
  if h : r.1 < 9 then rrChartFixedEntry u i n ⟨r.1,h⟩ r.2 m.1 m.2
  else if h : r.1 - 9 < 4 then
    rrVariableJet y (rrVariableZ x y) ⟨r.1-9,h⟩ r.2 m.1 m.2
  else 0

noncomputable def rrChartMatrix {K : Type*} [Field K] (u i : K)
    (x y : Fin 4 → K) (b : RRLabel) :
    Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K :=
  fun r j => rrChartEntry u i x y (rrN b)
    ((rrChartRows b).getD r.val (0,0))
    ((rrMonomials (rrN b)).getD j.val (0,0))


/-- Independent sparse sample rows transcribed from the original JSON master table,
    evaluated modulo 100049. The index is the column number, not the monomial exponent. -/
def rrSimpleSampleRows : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(0,0,[(0,1),(24,78697),(46,84660)]),
   (0,1,[(1,1),(25,78697),(47,84660)]),
   (0,2,[(2,1),(26,78697),(48,84660)]),
   (1,0,[(23,1),(45,21352),(65,84660)]),
   (1,1,[(22,1),(44,21352),(64,84660)]),
   (1,2,[(21,1),(43,21352),(63,84660)]),
   (4,0,(List.range 24).map fun j => (j,if j%2=0 then 1 else 100048)),
   (4,1,(List.range 22).map fun j => (24+j,if j%2=0 then 1 else 100048)),
   (5,0,[(0,1),(2,100048),(3,1),(5,100048),(6,1),(8,100048),(9,1),(11,100048),(12,1),(14,100048),(15,1),(17,100048),(18,1),(20,100048),(21,1),(23,100048)]),
   (5,1,[(1,1),(2,100048),(4,1),(5,100048),(7,1),(8,100048),(10,1),(11,100048),(13,1),(14,100048),(16,1),(17,100048),(19,1),(20,100048),(22,1),(23,100048)]),
   (5,2,[(24,1),(26,100048),(27,1),(29,100048),(30,1),(32,100048),(33,1),(35,100048),(36,1),(38,100048),(39,1),(41,100048),(42,1),(44,100048),(45,1)]),
   (5,3,[(25,1),(26,100048),(28,1),(29,100048),(31,1),(32,100048),(34,1),(35,100048),(37,1),(38,100048),(40,1),(41,100048),(43,1),(44,100048)]),
   (8,0,(List.range 24).map fun j => (j,1)),
   (8,1,(List.range 22).map fun j => (24+j,1))]

private theorem rrSamplePrime : Nat.Prime 100049 := by norm_num

local instance : Fact (Nat.Prime 100049) := ⟨rrSamplePrime⟩

def rrSimpleSampleCheck : Bool :=
  rrSimpleSampleRows.all fun (g,h,row) =>
    (List.range 66).all fun j =>
      let m := (rrMonomials 23).getD j (0,0)
      let v := (row.find? fun p => p.1 == j).map Prod.snd |>.getD 0
      rrSimpleJet (42704 : ZMod 100049) g h m.1 m.2 == (v : ZMod 100049)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrSimpleSampleCheck_true : rrSimpleSampleCheck = true := by decide


/-- Explicit coefficient formula for the first variable block, using s³ = -y. -/
def rrVariableFirstCoeff {K : Type*} [Field K] (x y : K)
    (h a b : ℕ) : K :=
  if a % 3 = h then (-y)^(a/3) * x^b else 0

/-- The first three rows of the original case-0000 pivot, in column order. -/
def rrFirstPivotRows : Fin 3 → Fin 18 → ZMod 100049 :=
  !![1,0,0,44623,0,0,36931,0,0,64934,17361,0,0,20496,0,0,45099,0;
     0,1,0,0,44623,0,0,36931,0,0,0,17361,0,0,20496,0,0,45099;
     0,0,1,0,0,44623,0,0,36931,0,0,0,17361,0,0,20496,0,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrFirstPivotRows_check :
    ∀ h : Fin 3, ∀ j : Fin 18,
      let m := (rrMonomials 9).getD j.val (0,0)
      rrVariableFirstCoeff (17361 : ZMod 100049) 55426 h.val m.1 m.2 =
        rrFirstPivotRows h j := by decide


open Polynomial in
theorem rrCubicPower_dvd_sub {K : Type*} [Field K] (y : K) (k : ℕ) :
    (X^3 + C y : Polynomial K) ∣ X^(3*k) - C ((-y)^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨X^3*q + C ((-y)^k), ?_⟩
    have hp : (X : Polynomial K)^(3*(k+1)) = X^(3*k)*X^3 := by
      rw [Nat.mul_succ, pow_add]
    have hc : C ((-y)^(k+1)) = C ((-y)^k)*(-C y) := by
      rw [pow_succ, map_mul, map_neg]
    rw [hp, hc]
    calc
      X^(3*k)*X^3 - C ((-y)^k)*(-C y) =
          X^3*(X^(3*k)-C ((-y)^k)) + (X^3+C y)*C ((-y)^k) := by ring
      _ = _ := by rw [hq]; ring

open Polynomial in
theorem rrFirstMonomial_dvd_sub {K : Type*} [Field K] (x y : K) (a b : ℕ) :
    (X^3 + C y : Polynomial K) ∣
      X^a * (C x)^b - C ((-y)^(a/3)*x^b)*X^(a%3) := by
  obtain ⟨q,hq⟩ := rrCubicPower_dvd_sub y (a/3)
  refine ⟨q * X^(a%3) * (C x)^b, ?_⟩
  have ha : a = 3*(a/3)+a%3 := by omega
  have hp : (X : Polynomial K)^a = X^(3*(a/3))*X^(a%3) := by
    calc
      X^a = X^(3*(a/3)+a%3) := congrArg (fun n : ℕ => (X : Polynomial K)^n) ha
      _ = _ := pow_add _ _ _
  have hc : C ((-y)^(a/3)*x^b) = C ((-y)^(a/3))*(C x)^b := by
    simp only [Polynomial.C_mul, Polynomial.C_pow]
  rw [hp, hc]
  calc
    X^(3*(a/3))*X^(a%3)*(C x)^b -
        C ((-y)^(a/3))*(C x)^b*X^(a%3) =
      (X^(3*(a/3))-C ((-y)^(a/3)))*X^(a%3)*(C x)^b := by ring
    _ = _ := by rw [hq]; ring


open Polynomial in
theorem rrFirstMonomial_mod {K : Type*} [Field K] (x y : K) (a b : ℕ) :
    (X^a * (C x)^b : Polynomial K) %ₘ (X^3+C y) =
      C ((-y)^(a/3)*x^b)*X^(a%3) := by
  have hm : (X^3+C y : Polynomial K).Monic := by monicity <;> norm_num
  rw [Polynomial.modByMonic_eq_of_dvd_sub hm (rrFirstMonomial_dvd_sub x y a b)]
  apply (Polynomial.modByMonic_eq_self_iff hm).2
  have hd : (X^3+C y : Polynomial K).degree = 3 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · simp
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
  rw [hd]
  apply lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
  rw [Polynomial.degree_X_pow]
  have hc : (C ((-y)^(a/3)*x^b) : Polynomial K).degree ≤ 0 := Polynomial.degree_C_le
  have hr : a%3 < 3 := Nat.mod_lt _ (by decide)
  calc
    (C ((-y)^(a/3)*x^b) : Polynomial K).degree + ((a%3 : ℕ) : WithBot ℕ) ≤
        0 + ((a%3 : ℕ) : WithBot ℕ) := by
      simpa only [add_comm] using (add_le_add_right hc ((a%3 : ℕ) : WithBot ℕ))
    _ < 3 := by simpa using hr

open Polynomial in
theorem rrVariableFirstCoeff_eq {K : Type*} [Field K]
    (x y : Fin 4 → K) (h a b : ℕ) :
    rrVariableJet y (rrVariableZ x y) 0 h a b =
      rrVariableFirstCoeff (x 0) (y 0) h a b := by
  simp only [rrVariableJet, rrVariableZ, rrVariableDivisor, Fin.val_zero, if_true]
  rw [rrFirstMonomial_mod]
  rw [Polynomial.coeff_C_mul_X_pow]
  simp only [rrVariableFirstCoeff, eq_comm]


/-- The second variable block reduces s^(a+2b) modulo s³+y⁻¹. -/
def rrVariableSecondCoeff {K : Type*} [Field K] (x y : K)
    (h a b : ℕ) : K :=
  rrVariableFirstCoeff (-x) y⁻¹ h (a+2*b) b

open Polynomial in
theorem rrSecondMonomial_rearrange {K : Type*} [Field K] (x : K) (a b : ℕ) :
    (X^a * (C (-x)*X^2)^b : Polynomial K) =
      X^(a+2*b)*(C (-x))^b := by
  rw [mul_pow, ← pow_mul, pow_add]
  ring

open Polynomial in
theorem rrVariableSecondCoeff_eq {K : Type*} [Field K]
    (x y : Fin 4 → K) (h a b : ℕ) :
    rrVariableJet y (rrVariableZ x y) 1 h a b =
      rrVariableSecondCoeff (x 1) (y 1) h a b := by
  have hz : rrVariableZ x y 1 = C (-x 1)*X^2 := by
    simp [rrVariableZ]
  have hd : rrVariableDivisor y 1 = X^3+C ((y 1)⁻¹) := by
    simp [rrVariableDivisor]
  unfold rrVariableJet
  rw [hz, hd, rrSecondMonomial_rearrange, rrFirstMonomial_mod]
  rw [Polynomial.coeff_C_mul_X_pow]
  simp only [rrVariableSecondCoeff, rrVariableFirstCoeff, eq_comm]


/-- One multiplication by X in the six-dimensional quotient, expressed
    entirely in field arithmetic. -/
def rrSixStep {K : Type*} [Field K] (c d : K) (v : Fin 6 → K) : Fin 6 → K :=
  ![-d*v 5, v 0, v 1, v 2-c*v 5, v 3, v 4]

open Polynomial in
noncomputable def rrSixPoly {K : Type*} [Field K] (v : Fin 6 → K) : Polynomial K :=
  C (v 0) + C (v 1)*X + C (v 2)*X^2 + C (v 3)*X^3 +
    C (v 4)*X^4 + C (v 5)*X^5

open Polynomial in
theorem rrSixStep_identity {K : Type*} [Field K] (c d : K) (v : Fin 6 → K) :
    X * rrSixPoly v - rrSixPoly (rrSixStep c d v) =
      (X^6 + C c*X^3 + C d)*C (v 5) := by
  simp [rrSixPoly, rrSixStep]
  ring

open Polynomial in
theorem rrSixStep_mod {K : Type*} [Field K] (c d : K) (v : Fin 6 → K) :
    (X * rrSixPoly v) %ₘ (X^6+C c*X^3+C d) =
      rrSixPoly (rrSixStep c d v) %ₘ (X^6+C c*X^3+C d) := by
  apply Polynomial.modByMonic_eq_of_dvd_sub
  · monicity <;> norm_num
  · exact ⟨C (v 5), rrSixStep_identity c d v⟩


/-- Iterate multiplication by X without constructing abstract polynomials. -/
def rrSixIter {K : Type*} [Field K] (c d : K) (v : Fin 6 → K) :
    ℕ → Fin 6 → K
  | 0 => v
  | n+1 => rrSixStep c d (rrSixIter c d v n)

open Polynomial in
theorem rrSixIter_dvd {K : Type*} [Field K] (c d : K) (v : Fin 6 → K) (n : ℕ) :
    (X^6+C c*X^3+C d : Polynomial K) ∣
      X^n * rrSixPoly v - rrSixPoly (rrSixIter c d v n) := by
  induction n with
  | zero => simp [rrSixIter]
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨X*q+C (rrSixIter c d v n 5), ?_⟩
    have hs := rrSixStep_identity c d (rrSixIter c d v n)
    simp only [rrSixIter, pow_succ]
    calc
      X^n*X*rrSixPoly v - rrSixPoly (rrSixStep c d (rrSixIter c d v n)) =
        X*(X^n*rrSixPoly v-rrSixPoly (rrSixIter c d v n)) +
        (X*rrSixPoly (rrSixIter c d v n)-rrSixPoly (rrSixStep c d (rrSixIter c d v n))) := by ring
      _ = _ := by rw [hq, hs]; ring

open Polynomial in
theorem rrSixIter_mod {K : Type*} [Field K] (c d : K) (v : Fin 6 → K) (n : ℕ) :
    (X^n * rrSixPoly v) %ₘ (X^6+C c*X^3+C d) =
      rrSixPoly (rrSixIter c d v n) %ₘ (X^6+C c*X^3+C d) := by
  apply Polynomial.modByMonic_eq_of_dvd_sub
  · monicity <;> norm_num
  · exact rrSixIter_dvd c d v n


open Polynomial in
theorem rrSixPoly_degree {K : Type*} [Field K] (v : Fin 6 → K) :
    (rrSixPoly v).degree ≤ 5 := by
  unfold rrSixPoly
  have h0 : (C (v 0)).degree ≤ (5 : WithBot ℕ) :=
    le_trans Polynomial.degree_C_le (by decide)
  have h1 : (C (v 1)*X).degree ≤ (5 : WithBot ℕ) := by
    simpa only [pow_one] using
      (le_trans (Polynomial.degree_C_mul_X_pow_le 1 (v 1)) (show (1 : WithBot ℕ) ≤ 5 by decide))
  have h2 : (C (v 2)*X^2).degree ≤ (5 : WithBot ℕ) :=
    le_trans (Polynomial.degree_C_mul_X_pow_le _ _) (by decide)
  have h3 : (C (v 3)*X^3).degree ≤ (5 : WithBot ℕ) :=
    le_trans (Polynomial.degree_C_mul_X_pow_le _ _) (by decide)
  have h4 : (C (v 4)*X^4).degree ≤ (5 : WithBot ℕ) :=
    le_trans (Polynomial.degree_C_mul_X_pow_le _ _) (by decide)
  have h5 : (C (v 5)*X^5).degree ≤ (5 : WithBot ℕ) :=
    Polynomial.degree_C_mul_X_pow_le _ _
  repeat' apply le_trans (Polynomial.degree_add_le _ _) (max_le _ _)
  all_goals assumption

open Polynomial in
theorem rrSixDivisor_degree {K : Type*} [Field K] (c d : K) :
    (X^6+C c*X^3+C d : Polynomial K).degree = 6 := by
  have hc : (C c*X^3 : Polynomial K).degree ≤ (3 : WithBot ℕ) :=
    Polynomial.degree_C_mul_X_pow_le _ _
  have hd : (C d : Polynomial K).degree ≤ 0 := Polynomial.degree_C_le
  have hx : (X^6 : Polynomial K).degree = 6 := by simp
  have h : (X^6+C c*X^3 : Polynomial K).degree = 6 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · exact hx
    · rw [hx]; exact lt_of_le_of_lt hc (by decide)
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · exact h
  · rw [h]; exact lt_of_le_of_lt hd (by decide)

open Polynomial in
theorem rrSixIter_exact {K : Type*} [Field K] (c d : K) (v : Fin 6 → K) (n : ℕ) :
    (X^n * rrSixPoly v) %ₘ (X^6+C c*X^3+C d) =
      rrSixPoly (rrSixIter c d v n) := by
  rw [rrSixIter_mod]
  have hm : (X^6+C c*X^3+C d : Polynomial K).Monic := by monicity <;> norm_num
  apply (Polynomial.modByMonic_eq_self_iff hm).2
  rw [rrSixDivisor_degree]
  exact lt_of_le_of_lt (rrSixPoly_degree _) (by decide)


open Polynomial in
theorem rrSixPoly_coeff {K : Type*} [Field K] (v : Fin 6 → K) (h : Fin 6) :
    (rrSixPoly v).coeff h.val = v h := by
  fin_cases h <;> simp only [rrSixPoly, Polynomial.coeff_add,
    Polynomial.C_mul_X_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.coeff_monomial, Polynomial.coeff_C] <;> norm_num <;>
    congr 1 <;> apply Fin.ext <;> decide

open Polynomial in
theorem rrSixIter_coeff {K : Type*} [Field K] (c d : K) (v : Fin 6 → K)
    (n : ℕ) (h : Fin 6) :
    ((X^n * rrSixPoly v) %ₘ (X^6+C c*X^3+C d)).coeff h.val =
      rrSixIter c d v n h := by
  rw [rrSixIter_exact, rrSixPoly_coeff]

/-- Multiplication in the quotient by summing six shifted coefficient vectors. -/
def rrSixMul {K : Type*} [Field K] (c d : K) (v w : Fin 6 → K) : Fin 6 → K :=
  fun h => ∑ j : Fin 6, w j * rrSixIter c d v j.val h

theorem rrSixMul_one {K : Type*} [Field K] (c d : K) (v : Fin 6 → K) :
    rrSixMul c d v ![1,0,0,0,0,0] = v := by
  funext h
  simp [rrSixMul, Fin.sum_univ_succ, rrSixIter]


open Polynomial in
theorem rrSixPoly_sum {K : Type*} [Field K] (v : Fin 6 → K) :
    rrSixPoly v = ∑ j : Fin 6, C (v j)*X^j.val := by
  simp [rrSixPoly, Fin.sum_univ_succ, add_assoc]

open Polynomial in
theorem rrSixPoly_linear {K : Type*} [Field K] (w : Fin 6 → K)
    (v : Fin 6 → Fin 6 → K) :
    rrSixPoly (fun h => ∑ j : Fin 6, w j * v j h) =
      ∑ j : Fin 6, C (w j)*rrSixPoly (v j) := by
  simp only [rrSixPoly_sum, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro h hh
  ring

open Polynomial in
theorem rrSixMul_dvd {K : Type*} [Field K] (c d : K) (v w : Fin 6 → K) :
    (X^6+C c*X^3+C d : Polynomial K) ∣
      rrSixPoly v * rrSixPoly w - rrSixPoly (rrSixMul c d v w) := by
  unfold rrSixMul
  rw [rrSixPoly_linear]
  rw [rrSixPoly_sum w, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  have h := rrSixIter_dvd c d v j.val
  convert dvd_mul_of_dvd_right h (C (w j)) using 1 <;> ring

open Polynomial in
theorem rrSixMul_exact {K : Type*} [Field K] (c d : K) (v w : Fin 6 → K) :
    (rrSixPoly v * rrSixPoly w) %ₘ (X^6+C c*X^3+C d) =
      rrSixPoly (rrSixMul c d v w) := by
  have hm : (X^6+C c*X^3+C d : Polynomial K).Monic := by monicity <;> norm_num
  rw [Polynomial.modByMonic_eq_of_dvd_sub hm (rrSixMul_dvd c d v w)]
  apply (Polynomial.modByMonic_eq_self_iff hm).2
  rw [rrSixDivisor_degree]
  exact lt_of_le_of_lt (rrSixPoly_degree _) (by decide)


def rrSixPow {K : Type*} [Field K] (c d : K) (v : Fin 6 → K) :
    ℕ → Fin 6 → K
  | 0 => ![1,0,0,0,0,0]
  | n+1 => rrSixMul c d (rrSixPow c d v n) v

open Polynomial in
theorem rrSixPoly_one {K : Type*} [Field K] :
    rrSixPoly (![1,0,0,0,0,0] : Fin 6 → K) = 1 := by
  simp [rrSixPoly]

open Polynomial in
theorem rrSixPoly_reduced {K : Type*} [Field K] (c d : K) (v : Fin 6 → K) :
    rrSixPoly v %ₘ (X^6+C c*X^3+C d) = rrSixPoly v := by
  have hm : (X^6+C c*X^3+C d : Polynomial K).Monic := by monicity <;> norm_num
  apply (Polynomial.modByMonic_eq_self_iff hm).2
  rw [rrSixDivisor_degree]
  exact lt_of_le_of_lt (rrSixPoly_degree _) (by decide)

open Polynomial in
theorem rrSixPow_exact {K : Type*} [Field K] (c d : K) (v : Fin 6 → K) (n : ℕ) :
    (rrSixPoly v)^n %ₘ (X^6+C c*X^3+C d) =
      rrSixPoly (rrSixPow c d v n) := by
  induction n with
  | zero =>
    rw [pow_zero, rrSixPow, ← rrSixPoly_one (K := K)]
    exact rrSixPoly_reduced c d _
  | succ n ih =>
    rw [pow_succ, Polynomial.mul_modByMonic, ih, rrSixPoly_reduced,
      rrSixMul_exact, rrSixPow]


/-- Computable representatives of the two factors in the variable Z numerator. -/
def rrSixBottomVec {K : Type*} [Field K] (c d : K) : Fin 6 → K :=
  ![(-d-1)/4,0,0,-c/4,0,0]

def rrSixInverseVec {K : Type*} [Field K] (c d : K) : Fin 6 → K :=
  ![0,-d⁻¹*c,0,0,-d⁻¹,0]

open Polynomial in
theorem rrSixBottom_identity {K : Type*} [Field K] (c d : K) :
    (rrBottom : Polynomial K) - rrSixPoly (rrSixBottomVec c d) =
      (X^6+C c*X^3+C d)*C (1/4 : K) := by
  simp [rrBottom, rrSixPoly, rrSixBottomVec, div_eq_mul_inv, sub_eq_add_neg,
    Polynomial.C_add, Polynomial.C_mul, Polynomial.C_neg]
  ring

open Polynomial in
theorem rrSixInverse_identity {K : Type*} [Field K] (c d : K) :
    rrInverseXsq c d = rrSixPoly (rrSixInverseVec c d) := by
  simp [rrInverseXsq, rrSixPoly, rrSixInverseVec]
  ring

open Polynomial in
theorem rrSixBottom_exact {K : Type*} [Field K] (c d : K) :
    (rrBottom : Polynomial K) %ₘ (X^6+C c*X^3+C d) =
      rrSixPoly (rrSixBottomVec c d) := by
  have hm : (X^6+C c*X^3+C d : Polynomial K).Monic := by monicity <;> norm_num
  rw [Polynomial.modByMonic_eq_of_dvd_sub hm
    (show (X^6+C c*X^3+C d : Polynomial K) ∣
      rrBottom - rrSixPoly (rrSixBottomVec c d) from
        ⟨C (1/4 : K), rrSixBottom_identity c d⟩)]
  exact rrSixPoly_reduced c d _

def rrSixZVec {K : Type*} [Field K] (c d k : K) : Fin 6 → K :=
  rrSixMul c d ![k,0,0,0,0,0]
    (rrSixMul c d (rrSixBottomVec c d) (rrSixInverseVec c d))

def rrSixVariableCoeff {K : Type*} [Field K] (c d k : K)
    (h : Fin 6) (a b : ℕ) : K :=
  rrSixIter c d (rrSixPow c d (rrSixZVec c d k) b) a h


open Polynomial in
theorem rrSixScalar_poly {K : Type*} [Field K] (k : K) :
    rrSixPoly (![k,0,0,0,0,0] : Fin 6 → K) = C k := by
  simp [rrSixPoly]

open Polynomial in
theorem rrSixZ_exact {K : Type*} [Field K] (c d k : K) :
    (C k * rrBottom * rrInverseXsq c d) %ₘ (X^6+C c*X^3+C d) =
      rrSixPoly (rrSixZVec c d k) := by
  have he : (C k * rrBottom * rrInverseXsq c d : Polynomial K) =
      C k * (rrBottom * rrInverseXsq c d) := by ring
  rw [he, Polynomial.mul_modByMonic, Polynomial.mul_modByMonic rrBottom,
    rrSixBottom_exact, rrSixInverse_identity, rrSixPoly_reduced,
    rrSixMul_exact, ← rrSixScalar_poly k, rrSixPoly_reduced, rrSixMul_exact]
  rfl

open Polynomial in
theorem rrSixVariableCoeff_exact {K : Type*} [Field K] (c d k : K)
    (h : Fin 6) (a b : ℕ) :
    ((X^a * ((C k * rrBottom * rrInverseXsq c d) %ₘ
      (X^6+C c*X^3+C d))^b) %ₘ (X^6+C c*X^3+C d)).coeff h.val =
      rrSixVariableCoeff c d k h a b := by
  rw [rrSixZ_exact, Polynomial.mul_modByMonic, rrSixPow_exact]
  rw [← rrSixPoly_reduced c d (rrSixPow c d (rrSixZVec c d k) b),
    ← Polynomial.mul_modByMonic, rrSixIter_coeff]
  rfl


def rrVariableCoeffComputable {K : Type*} [Field K] (x y : Fin 4 → K)
    (g : Fin 4) (h a b : ℕ) : K :=
  if g.val = 0 then rrVariableFirstCoeff (x 0) (y 0) h a b
  else if g.val = 1 then rrVariableSecondCoeff (x 1) (y 1) h a b
  else if hh : h < 6 then
    if g.val = 2 then rrSixVariableCoeff (2*y 2) 1 (x 2)⁻¹ ⟨h,hh⟩ a b
    else rrSixVariableCoeff 0 ((2-y 3)/(2+y 3)) (x 3) ⟨h,hh⟩ a b
  else 0

open Polynomial in
theorem rrVariableCoeffComputable_eq {K : Type*} [Field K]
    (x y : Fin 4 → K) (g : Fin 4) (h a b : ℕ) (hh : h < 6) :
    rrVariableJet y (rrVariableZ x y) g h a b =
      rrVariableCoeffComputable x y g h a b := by
  fin_cases g
  · exact rrVariableFirstCoeff_eq x y h a b
  · exact rrVariableSecondCoeff_eq x y h a b
  · change ((X^a * ((C ((x 2)⁻¹) * rrBottom * rrInverseXsq (2*y 2) 1) %ₘ
        (X^6+C (2*y 2)*X^3+1))^b) %ₘ (X^6+C (2*y 2)*X^3+1)).coeff h = _
    simp only [rrVariableCoeffComputable, Fin.val_two, Fin.val_zero, Fin.val_one,
      Nat.reduceEqDiff, if_false, if_true, dif_pos hh]
    simpa only [map_one] using rrSixVariableCoeff_exact (2*y 2) 1 (x 2)⁻¹ ⟨h,hh⟩ a b
  · have he := rrSixVariableCoeff_exact (0 : K) ((2-y 3)/(2+y 3)) (x 3) ⟨h,hh⟩ a b
    simpa [rrVariableJet, rrVariableZ, rrVariableDivisor, rrVariableCoeffComputable, hh] using he


def rrCaseZeroVariablePivot : Matrix (Fin 18) (Fin 18) (ZMod 100049) :=
  fun r j =>
    let m := (rrMonomials 9).getD j.val (0,0)
    let g : Fin 4 := if r.val < 3 then 0 else if r.val < 6 then 1 else if r.val < 12 then 2 else 3
    let h := if r.val < 3 then r.val else if r.val < 6 then r.val-3 else if r.val < 12 then r.val-6 else r.val-12
    rrVariableCoeffComputable ![17361,18572,16047,32783] ![55426,36591,33476,848] g h m.1 m.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrCaseZeroVariablePivot_check :
    ∀ r j : Fin 18, rrCaseZeroVariablePivot r j = rrA0000 r j := by decide


theorem rrCaseZeroVariablePivot_eq : rrCaseZeroVariablePivot = rrA0000 := by
  ext r j
  exact rrCaseZeroVariablePivot_check r j

theorem rrCaseZeroVariablePivot_det : rrCaseZeroVariablePivot.det ≠ 0 := by
  rw [rrCaseZeroVariablePivot_eq]
  exact rrDet0000

/-- Transfer the concrete computed pivot entries to the abstract variable Jet. -/
theorem rrCaseZeroAbstractEntry (r j : Fin 18) :
    let x : Fin 4 → ZMod 100049 := ![17361,18572,16047,32783]
    let y : Fin 4 → ZMod 100049 := ![55426,36591,33476,848]
    let m := (rrMonomials 9).getD j.val (0,0)
    let g : Fin 4 := if r.val < 3 then 0 else if r.val < 6 then 1 else if r.val < 12 then 2 else 3
    let h := if r.val < 3 then r.val else if r.val < 6 then r.val-3 else if r.val < 12 then r.val-6 else r.val-12
    rrVariableJet y (rrVariableZ x y) g h m.1 m.2 = rrA0000 r j := by
  dsimp only
  rw [rrVariableCoeffComputable_eq]
  · exact rrCaseZeroVariablePivot_check r j
  · split <;> try omega
    split <;> try omega
    split <;> omega


/-- Companion recurrence for X²+pX+q, used in both Weierstrass blocks. -/
def rrTwoStep {K : Type*} [Field K] (p q : K) (v : Fin 2 → K) : Fin 2 → K :=
  ![-q*v 1, v 0-p*v 1]

def rrTwoIter {K : Type*} [Field K] (p q : K) (v : Fin 2 → K) :
    ℕ → Fin 2 → K
  | 0 => v
  | n+1 => rrTwoStep p q (rrTwoIter p q v n)

open Polynomial in
noncomputable def rrTwoPoly {K : Type*} [Field K] (v : Fin 2 → K) : Polynomial K :=
  C (v 0)+C (v 1)*X

open Polynomial in
theorem rrTwoStep_identity {K : Type*} [Field K] (p q : K) (v : Fin 2 → K) :
    X * rrTwoPoly v - rrTwoPoly (rrTwoStep p q v) =
      (X^2+C p*X+C q)*C (v 1) := by
  simp [rrTwoPoly, rrTwoStep, sub_eq_add_neg, Polynomial.C_add,
    Polynomial.C_mul, Polynomial.C_neg]
  ring

open Polynomial in
theorem rrTwoIter_dvd {K : Type*} [Field K] (p q : K) (v : Fin 2 → K) (n : ℕ) :
    (X^2+C p*X+C q : Polynomial K) ∣
      X^n * rrTwoPoly v - rrTwoPoly (rrTwoIter p q v n) := by
  induction n with
  | zero => simp [rrTwoIter]
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨X*z+C (rrTwoIter p q v n 1), ?_⟩
    have hs := rrTwoStep_identity p q (rrTwoIter p q v n)
    simp only [rrTwoIter, pow_succ]
    calc
      X^n*X*rrTwoPoly v - rrTwoPoly (rrTwoStep p q (rrTwoIter p q v n)) =
        X*(X^n*rrTwoPoly v-rrTwoPoly (rrTwoIter p q v n)) +
        (X*rrTwoPoly (rrTwoIter p q v n)-rrTwoPoly (rrTwoStep p q (rrTwoIter p q v n))) := by ring
      _ = _ := by rw [hz, hs]; ring

open Polynomial in
theorem rrTwoIter_mod {K : Type*} [Field K] (p q : K) (v : Fin 2 → K) (n : ℕ) :
    (X^n * rrTwoPoly v) %ₘ (X^2+C p*X+C q) =
      rrTwoPoly (rrTwoIter p q v n) %ₘ (X^2+C p*X+C q) := by
  apply Polynomial.modByMonic_eq_of_dvd_sub
  · monicity <;> norm_num
  · exact rrTwoIter_dvd p q v n


open Polynomial in
theorem rrTwoPoly_degree {K : Type*} [Field K] (v : Fin 2 → K) :
    (rrTwoPoly v).degree ≤ 1 := by
  unfold rrTwoPoly
  apply le_trans (Polynomial.degree_add_le _ _) (max_le _ _)
  · exact le_trans Polynomial.degree_C_le (by decide)
  · simpa only [pow_one] using (Polynomial.degree_C_mul_X_pow_le 1 (v 1))

open Polynomial in
theorem rrTwoIter_exact {K : Type*} [Field K] (p q : K) (v : Fin 2 → K) (n : ℕ) :
    (X^n * rrTwoPoly v) %ₘ (X^2+C p*X+C q) =
      rrTwoPoly (rrTwoIter p q v n) := by
  rw [rrTwoIter_mod]
  have hm : (X^2+C p*X+C q : Polynomial K).Monic := by monicity <;> norm_num
  apply (Polynomial.modByMonic_eq_self_iff hm).2
  have hp : (C p*X : Polynomial K).degree ≤ 1 := by
    simpa only [pow_one] using (Polynomial.degree_C_mul_X_pow_le 1 p)
  have hx : (X^2 : Polynomial K).degree = 2 := by simp
  have hd : (X^2+C p*X : Polynomial K).degree = 2 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · exact hx
    · rw [hx]; exact lt_of_le_of_lt hp (by decide)
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · rw [hd]; exact lt_of_le_of_lt (rrTwoPoly_degree _) (by decide)
  · rw [hd]; exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)

open Polynomial in
theorem rrTwoPoly_coeff {K : Type*} [Field K] (v : Fin 2 → K) (h : Fin 2) :
    (rrTwoPoly v).coeff h.val = v h := by
  fin_cases h <;> simp only [rrTwoPoly, Polynomial.coeff_add,
    Polynomial.C_mul_X_eq_monomial, Polynomial.coeff_monomial,
    Polynomial.coeff_C] <;> norm_num <;> congr 1 <;> apply Fin.ext <;> decide

open Polynomial in
theorem rrTwoPower_coeff {K : Type*} [Field K] (p q : K) (n : ℕ) (h : Fin 2) :
    ((X^n : Polynomial K) %ₘ (X^2+C p*X+C q)).coeff h.val =
      rrTwoIter p q ![1,0] n h := by
  have he : rrTwoPoly (![1,0] : Fin 2 → K) = 1 := by simp [rrTwoPoly]
  have ht := rrTwoIter_exact p q (![1,0] : Fin 2 → K) n
  rw [he, mul_one] at ht
  rw [ht, rrTwoPoly_coeff]

def rrWeierstrassComputable {K : Type*} [Field K] (u i : K)
    (g h a b : ℕ) : K :=
  let c := u^2*i/2
  let p := if g = 2 then 0 else c
  let q := if g = 2 then -(c^2) else c^2
  let e := (a+b)/3
  if h/2 = (a+b)%3 then
    2^e * rrTwoIter p q ![1,0] (3*e+b) ⟨h%2,Nat.mod_lt _ (by decide)⟩
  else 0

open Polynomial in
theorem rrWeierstrassComputable_eq {K : Type*} [Field K] (u i : K)
    (g h a b : ℕ) :
    rrWeierstrassJet u i g h a b = rrWeierstrassComputable u i g h a b := by
  unfold rrWeierstrassJet rrWeierstrassComputable
  split_ifs <;> try rfl
  · have he := rrTwoPower_coeff (0 : K) (-(u^2*i/2)^2)
      (3*((a+b)/3)+b) ⟨h%2,Nat.mod_lt _ (by decide)⟩
    simp only [map_zero, zero_mul, add_zero, map_neg] at he
    simpa only [sub_eq_add_neg] using
      (congrArg (fun z : K => 2^((a+b)/3)*z) he)
  · have he := rrTwoPower_coeff (u^2*i/2) ((u^2*i/2)^2)
      (3*((a+b)/3)+b) ⟨h%2,Nat.mod_lt _ (by decide)⟩
    exact congrArg (fun z : K => 2^((a+b)/3)*z) he


/-- Companion recurrence for a general monic quartic. -/
def rrFourStep {K : Type*} [Field K] (d : Fin 4 → K) (v : Fin 4 → K) : Fin 4 → K :=
  ![-d 0*v 3, v 0-d 1*v 3, v 1-d 2*v 3, v 2-d 3*v 3]

def rrFourIter {K : Type*} [Field K] (d : Fin 4 → K) (v : Fin 4 → K) :
    ℕ → Fin 4 → K
  | 0 => v
  | n+1 => rrFourStep d (rrFourIter d v n)

open Polynomial in
noncomputable def rrFourPoly {K : Type*} [Field K] (v : Fin 4 → K) : Polynomial K :=
  C (v 0)+C (v 1)*X+C (v 2)*X^2+C (v 3)*X^3

open Polynomial in
theorem rrFourStep_identity {K : Type*} [Field K] (d v : Fin 4 → K) :
    X * rrFourPoly v - rrFourPoly (rrFourStep d v) =
      (X^4+rrFourPoly d)*C (v 3) := by
  simp [rrFourPoly, rrFourStep, sub_eq_add_neg, Polynomial.C_add,
    Polynomial.C_mul, Polynomial.C_neg]
  ring

open Polynomial in
theorem rrFourIter_dvd {K : Type*} [Field K] (d v : Fin 4 → K) (n : ℕ) :
    (X^4+rrFourPoly d : Polynomial K) ∣
      X^n * rrFourPoly v - rrFourPoly (rrFourIter d v n) := by
  induction n with
  | zero => simp [rrFourIter]
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨X*z+C (rrFourIter d v n 3), ?_⟩
    have hs := rrFourStep_identity d (rrFourIter d v n)
    simp only [rrFourIter, pow_succ]
    calc
      X^n*X*rrFourPoly v - rrFourPoly (rrFourStep d (rrFourIter d v n)) =
        X*(X^n*rrFourPoly v-rrFourPoly (rrFourIter d v n)) +
        (X*rrFourPoly (rrFourIter d v n)-rrFourPoly (rrFourStep d (rrFourIter d v n))) := by ring
      _ = _ := by rw [hz, hs]; ring

open Polynomial in
theorem rrFourPoly_degree {K : Type*} [Field K] (v : Fin 4 → K) :
    (rrFourPoly v).degree ≤ 3 := by
  unfold rrFourPoly
  have h0 : (C (v 0)).degree ≤ (3 : WithBot ℕ) :=
    le_trans Polynomial.degree_C_le (by decide)
  have h1 : (C (v 1)*X).degree ≤ (3 : WithBot ℕ) := by
    simpa only [pow_one] using
      (le_trans (Polynomial.degree_C_mul_X_pow_le 1 (v 1)) (show (1 : WithBot ℕ) ≤ 3 by decide))
  have h2 : (C (v 2)*X^2).degree ≤ (3 : WithBot ℕ) :=
    le_trans (Polynomial.degree_C_mul_X_pow_le _ _) (by decide)
  have h3 : (C (v 3)*X^3).degree ≤ (3 : WithBot ℕ) :=
    Polynomial.degree_C_mul_X_pow_le _ _
  repeat' apply le_trans (Polynomial.degree_add_le _ _) (max_le _ _)
  all_goals assumption


open Polynomial in
theorem rrFourDivisor_degree {K : Type*} [Field K] (d : Fin 4 → K) :
    (X^4+rrFourPoly d : Polynomial K).degree = 4 := by
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · simp
  · rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt (rrFourPoly_degree _) (by decide)

open Polynomial in
theorem rrFourDivisor_monic {K : Type*} [Field K] (d : Fin 4 → K) :
    (X^4+rrFourPoly d : Polynomial K).Monic := by
  apply Polynomial.monic_X_pow_add
  exact lt_of_le_of_lt (rrFourPoly_degree _) (by decide)

open Polynomial in
theorem rrFourReduced {K : Type*} [Field K] (d v : Fin 4 → K) :
    rrFourPoly v %ₘ (X^4+rrFourPoly d) = rrFourPoly v := by
  apply (Polynomial.modByMonic_eq_self_iff (rrFourDivisor_monic d)).2
  rw [rrFourDivisor_degree]
  exact lt_of_le_of_lt (rrFourPoly_degree _) (by decide)

open Polynomial in
theorem rrFourIter_exact {K : Type*} [Field K] (d v : Fin 4 → K) (n : ℕ) :
    (X^n*rrFourPoly v) %ₘ (X^4+rrFourPoly d) =
      rrFourPoly (rrFourIter d v n) := by
  rw [Polynomial.modByMonic_eq_of_dvd_sub (rrFourDivisor_monic d) (rrFourIter_dvd d v n)]
  exact rrFourReduced d _

open Polynomial in
theorem rrFourPoly_coeff {K : Type*} [Field K] (v : Fin 4 → K) (h : Fin 4) :
    (rrFourPoly v).coeff h.val = v h := by
  fin_cases h <;> simp only [rrFourPoly, Polynomial.coeff_add,
    Polynomial.C_mul_X_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.coeff_monomial, Polynomial.coeff_C] <;> norm_num <;>
    congr 1 <;> apply Fin.ext <;> decide

def rrFourMul {K : Type*} [Field K] (d v w : Fin 4 → K) : Fin 4 → K :=
  fun h => ∑ j : Fin 4, w j * rrFourIter d v j.val h

open Polynomial in
theorem rrFourPoly_sum {K : Type*} [Field K] (v : Fin 4 → K) :
    rrFourPoly v = ∑ j : Fin 4, C (v j)*X^j.val := by
  simp [rrFourPoly, Fin.sum_univ_succ, add_assoc]

open Polynomial in
theorem rrFourPoly_linear {K : Type*} [Field K] (w : Fin 4 → K)
    (v : Fin 4 → Fin 4 → K) :
    rrFourPoly (fun h => ∑ j : Fin 4, w j * v j h) =
      ∑ j : Fin 4, C (w j)*rrFourPoly (v j) := by
  simp only [rrFourPoly_sum, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro h hh
  ring

open Polynomial in
theorem rrFourMul_dvd {K : Type*} [Field K] (d v w : Fin 4 → K) :
    (X^4+rrFourPoly d : Polynomial K) ∣
      rrFourPoly v * rrFourPoly w - rrFourPoly (rrFourMul d v w) := by
  unfold rrFourMul
  rw [rrFourPoly_linear, rrFourPoly_sum w, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  have h := rrFourIter_dvd d v j.val
  convert dvd_mul_of_dvd_right h (C (w j)) using 1 <;> ring

open Polynomial in
theorem rrFourMul_exact {K : Type*} [Field K] (d v w : Fin 4 → K) :
    (rrFourPoly v * rrFourPoly w) %ₘ (X^4+rrFourPoly d) =
      rrFourPoly (rrFourMul d v w) := by
  rw [Polynomial.modByMonic_eq_of_dvd_sub (rrFourDivisor_monic d) (rrFourMul_dvd d v w)]
  exact rrFourReduced d _


def rrFourPow {K : Type*} [Field K] (d v : Fin 4 → K) : ℕ → Fin 4 → K
  | 0 => ![1,0,0,0]
  | n+1 => rrFourMul d (rrFourPow d v n) v

open Polynomial in
theorem rrFourPoly_one {K : Type*} [Field K] :
    rrFourPoly (![1,0,0,0] : Fin 4 → K) = 1 := by simp [rrFourPoly]

open Polynomial in
theorem rrFourPow_exact {K : Type*} [Field K] (d v : Fin 4 → K) (n : ℕ) :
    (rrFourPoly v)^n %ₘ (X^4+rrFourPoly d) = rrFourPoly (rrFourPow d v n) := by
  induction n with
  | zero =>
    rw [pow_zero, rrFourPow, ← rrFourPoly_one (K := K)]
    exact rrFourReduced d _
  | succ n ih =>
    rw [pow_succ, Polynomial.mul_modByMonic, ih, rrFourReduced, rrFourMul_exact, rrFourPow]

def rrFourJetD {K : Type*} [Field K] (u m : K) : Fin 4 → K :=
  ![u^2/2, m*(1+u+u^2/2), m^2*(2+u+u^2/2), m^3*(u+u^2)]

def rrFourJetZ {K : Type*} [Field K] (u m : K) : Fin 4 → K :=
  ![-1-u/2-u^2/2, m*(-2-3*u/2-u^2), m^2*(-1-3*u/2-u^2), m^3*(-1-u^2/2)]

def rrFourMonomialCoeff {K : Type*} [Field K] (d z : Fin 4 → K)
    (a b : ℕ) (h : Fin 4) : K :=
  rrFourIter d (rrFourPow d z b) a h

open Polynomial in
theorem rrFourMonomialCoeff_exact {K : Type*} [Field K] (d z : Fin 4 → K)
    (a b : ℕ) (h : Fin 4) :
    ((X^a*(rrFourPoly z)^b) %ₘ (X^4+rrFourPoly d)).coeff h.val =
      rrFourMonomialCoeff d z a b h := by
  rw [Polynomial.mul_modByMonic, rrFourPow_exact]
  rw [← rrFourReduced d (rrFourPow d z b), ← Polynomial.mul_modByMonic,
    rrFourIter_exact, rrFourPoly_coeff]
  rfl

def rrQuarticComputable {K : Type*} [Field K] (u : K) (g h a b : ℕ) : K :=
  let m : K := if g = 6 then 1 else -1
  let d := rrFourJetD u m
  let z := rrFourJetZ u m
  if hh : h < 4 then rrFourMonomialCoeff d z a b ⟨h,hh⟩
  else if hh : h-4 < 4 then
    (2*(a : K))*rrFourMonomialCoeff d z (a-1) (b+2) ⟨h-4,hh⟩ +
    (b : K)*rrFourMonomialCoeff d z (a+5) (b-1) ⟨h-4,hh⟩
  else 0


open Polynomial in
theorem rrQuarticComputable_eq {K : Type*} [Field K] (u : K)
    (g h a b : ℕ) (hh : h < 8) :
    rrQuarticJet u g h a b = rrQuarticComputable u g h a b := by
  let m : K := if g = 6 then 1 else -1
  let d := rrFourJetD u m
  let z := rrFourJetZ u m
  have hd : (X^4+rrFourPoly d : Polynomial K) =
      X^4 + C (m^3*(u+u^2))*X^3 +
      C (m^2*(2+u+u^2/2))*X^2 + C (m*(1+u+u^2/2))*X + C (u^2/2) := by
    simp [d, rrFourJetD, rrFourPoly]
    ring
  have hz : rrFourPoly z =
      C (-1-u/2-u^2/2) + C (m*(-2-3*u/2-u^2))*X +
      C (m^2*(-1-3*u/2-u^2))*X^2 + C (m^3*(-1-u^2/2))*X^3 := by
    simp [z, rrFourJetZ, rrFourPoly]
  by_cases h4 : h < 4
  · have he := rrFourMonomialCoeff_exact d z a b ⟨h,h4⟩
    rw [hd,hz] at he
    simpa only [rrQuarticJet, rrQuarticComputable, if_pos h4, dif_pos h4, m, d, z] using he
  · have hr : h-4 < 4 := by omega
    have he := rrFourMonomialCoeff_exact d z (a-1) (b+2) ⟨h-4,hr⟩
    have hf := rrFourMonomialCoeff_exact d z (a+5) (b-1) ⟨h-4,hr⟩
    rw [hd,hz] at he hf
    simpa only [rrQuarticJet, rrQuarticComputable, if_neg h4, dif_neg h4, dif_pos hr, m, d, z] using
      (congrArg₂ (fun s t : K => (2*(a : K))*s + (b : K)*t) he hf)

def rrFixedComputable {K : Type*} [Field K] (u i : K) (g h a b : ℕ) : K :=
  if g = 2 ∨ g = 3 then rrWeierstrassComputable u i g h a b
  else if g = 6 ∨ g = 7 then rrQuarticComputable u g h a b
  else rrSimpleJet u g h a b

theorem rrFixedComputable_eq {K : Type*} [Field K] (u i : K)
    (g h a b : ℕ) (hh : h < 8) :
    rrFixedJet u i g h a b = rrFixedComputable u i g h a b := by
  unfold rrFixedJet rrFixedComputable
  split_ifs
  · exact rrWeierstrassComputable_eq u i g h a b
  · exact rrQuarticComputable_eq u g h a b hh
  · rfl


def rrChartEntryComputable {K : Type*} [Field K] (u i : K)
    (x y : Fin 4 → K) (n : ℕ) (r m : ℕ × ℕ) : K :=
  if r.1 < 9 then
    rrFixedComputable u i r.1 r.2 (if r.1 = 1 then m.1+23-n else m.1) m.2
  else if h : r.1-9 < 4 then
    rrVariableCoeffComputable x y ⟨r.1-9,h⟩ r.2 m.1 m.2
  else 0

theorem rrChartEntryComputable_eq {K : Type*} [Field K] (u i : K)
    (x y : Fin 4 → K) (n : ℕ) (r m : ℕ × ℕ)
    (hf : r.1 < 9 → r.2 < 8) (hv : 9 ≤ r.1 → r.2 < 6) :
    rrChartEntry u i x y n r m = rrChartEntryComputable u i x y n r m := by
  by_cases h₁ : r.1 < 9
  · simpa only [rrChartEntry, rrChartEntryComputable, dif_pos h₁, if_pos h₁,
      rrChartFixedEntry] using
      (rrFixedComputable_eq u i r.1 r.2 (if r.1 = 1 then m.1+23-n else m.1) m.2 (hf h₁))
  · by_cases h₂ : r.1-9 < 4
    · simpa only [rrChartEntry, rrChartEntryComputable, dif_neg h₁, if_neg h₁,
        dif_pos h₂] using
        (rrVariableCoeffComputable_eq x y ⟨r.1-9,h₂⟩ r.2 m.1 m.2 (hv (by omega)))
    · simp only [rrChartEntry, rrChartEntryComputable, dif_neg h₁, if_neg h₁, dif_neg h₂]

def rrChartMatrixComputable {K : Type*} [Field K] (u i : K)
    (x y : Fin 4 → K) (b : RRLabel) :
    Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K :=
  fun r j => rrChartEntryComputable u i x y (rrN b)
    ((rrChartRows b).getD r.val (0,0))
    ((rrMonomials (rrN b)).getD j.val (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrChartRowBounds :
    ∀ b : RRLabel, ∀ r : Fin (rrRowCount (rrN b)),
      let p := (rrChartRows b).getD r.val (0,0)
      (p.1 < 9 → p.2 < 8) ∧ (9 ≤ p.1 → p.2 < 6) := by decide

theorem rrChartMatrixComputable_eq {K : Type*} [Field K] (u i : K)
    (x y : Fin 4 → K) (b : RRLabel) :
    rrChartMatrix u i x y b = rrChartMatrixComputable u i x y b := by
  ext r j
  exact rrChartEntryComputable_eq u i x y (rrN b) _ _
    (rrChartRowBounds b r).1 (rrChartRowBounds b r).2


/-- Check the complete zero-label chart's leading square pivot using the
    unified chart implementation, rather than the separate variable-only code. -/
def rrZeroLabel : RRLabel := (fun _ => 0, fun _ => 0)

def rrSampleChart (b : RRLabel) :=
  rrChartMatrixComputable (42704 : RRField) 17682
    (fun j => (rrPoints j).1) (fun j => (rrPoints j).2) b

def rrZeroChartPivot : Matrix (Fin 18) (Fin 18) RRField :=
  fun r j => rrSampleChart rrZeroLabel
    ⟨r.val, by have hr := r.isLt; change r.val < 18; exact hr⟩
    ⟨j.val, by have hj := j.isLt; change j.val < 24; omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrZeroChartPivot_check :
    ∀ r j : Fin 18, rrZeroChartPivot r j = rrA0000 r j := by decide

theorem rrZeroChartPivot_det : rrZeroChartPivot.det ≠ 0 := by
  have he : rrZeroChartPivot = rrA0000 := by
    ext r j
    exact rrZeroChartPivot_check r j
  rw [he]
  exact rrDet0000


/-- Extract a square minor using the actual certificate column indices. -/
def rrSamplePivot (b : RRLabel)
    (cols : Fin (rrRowCount (rrN b)) → Fin (rrColumnCount (rrN b))) :
    Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) RRField :=
  fun r j => rrSampleChart b r (cols j)

theorem rrSamplePivot_eq (b : RRLabel)
    (cols : Fin (rrRowCount (rrN b)) → Fin (rrColumnCount (rrN b)))
    (A : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) RRField)
    (hc : ∀ r j, rrSampleChart b r (cols j) = A r j) :
    rrSamplePivot b cols = A := by
  ext r j
  exact hc r j

theorem rrSamplePivot_det_of_certificate (b : RRLabel)
    (cols : Fin (rrRowCount (rrN b)) → Fin (rrColumnCount (rrN b)))
    (A : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) RRField)
    (hc : ∀ r j, rrSampleChart b r (cols j) = A r j)
    (ha : A.det ≠ 0) :
    (rrSamplePivot b cols).det ≠ 0 := by
  rw [rrSamplePivot_eq b cols A hc]
  exact ha

theorem rrAbstractSamplePivot_det (b : RRLabel)
    (cols : Fin (rrRowCount (rrN b)) → Fin (rrColumnCount (rrN b)))
    (A : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) RRField)
    (hc : ∀ r j, rrSampleChart b r (cols j) = A r j)
    (ha : A.det ≠ 0) :
    (Matrix.of (fun r j => rrChartMatrix (42704 : RRField) 17682
      (fun k => (rrPoints k).1) (fun k => (rrPoints k).2) b r (cols j))).det ≠ 0 := by
  rw [rrChartMatrixComputable_eq]
  exact rrSamplePivot_det_of_certificate b cols A hc ha


/-- A certificate must identify its actual columns and verify every entry. -/
def rrPivotMatches (b : RRLabel)
    (cols : Fin (rrRowCount (rrN b)) → Fin (rrColumnCount (rrN b)))
    (A : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) RRField) : Bool :=
  (List.finRange (rrRowCount (rrN b))).all fun r =>
    (List.finRange (rrRowCount (rrN b))).all fun j =>
      decide (rrSampleChart b r (cols j) = A r j)

theorem rrPivotMatches_sound (b : RRLabel)
    (cols : Fin (rrRowCount (rrN b)) → Fin (rrColumnCount (rrN b)))
    (A : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) RRField)
    (h : rrPivotMatches b cols A = true) :
    ∀ r j, rrSampleChart b r (cols j) = A r j := by
  intro r j
  unfold rrPivotMatches at h
  have hr := List.all_eq_true.mp h r (by simp)
  have hj := List.all_eq_true.mp hr j (by simp)
  exact of_decide_eq_true hj

theorem rrPivotMatches_det (b : RRLabel)
    (cols : Fin (rrRowCount (rrN b)) → Fin (rrColumnCount (rrN b)))
    (A : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) RRField)
    (h : rrPivotMatches b cols A = true) (ha : A.det ≠ 0) :
    (rrSamplePivot b cols).det ≠ 0 :=
  rrSamplePivot_det_of_certificate b cols A (rrPivotMatches_sound b cols A h) ha



def rrLabel0001 : RRLabel := (![0,0,0,0], ![0,0,0,1])
def rrCols0001 : Fin (rrRowCount (rrN rrLabel0001)) → Fin (rrColumnCount (rrN rrLabel0001)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 24 at hj; change j.val < 30; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0001 : rrPivotMatches rrLabel0001 rrCols0001 rrA0001 = true := by decide
theorem rrLinkedDet0001 : (rrSamplePivot rrLabel0001 rrCols0001).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0001 rrDet0001

def rrLabel0002 : RRLabel := (![0,0,0,0], ![0,0,0,2])
def rrCols0002 : Fin (rrRowCount (rrN rrLabel0002)) → Fin (rrColumnCount (rrN rrLabel0002)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 27 at hj; change j.val < 33; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0002 : rrPivotMatches rrLabel0002 rrCols0002 rrA0002 = true := by decide
theorem rrLinkedDet0002 : (rrSamplePivot rrLabel0002 rrCols0002).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0002 rrDet0002

def rrLabel0003 : RRLabel := (![0,0,0,0], ![0,0,1,0])
def rrCols0003 : Fin (rrRowCount (rrN rrLabel0003)) → Fin (rrColumnCount (rrN rrLabel0003)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 24 at hj; change j.val < 30; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0003 : rrPivotMatches rrLabel0003 rrCols0003 rrA0003 = true := by decide
theorem rrLinkedDet0003 : (rrSamplePivot rrLabel0003 rrCols0003).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0003 rrDet0003

def rrLabel0004 : RRLabel := (![0,0,0,0], ![0,0,1,1])
def rrCols0004 : Fin (rrRowCount (rrN rrLabel0004)) → Fin (rrColumnCount (rrN rrLabel0004)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 27 at hj; change j.val < 33; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0004 : rrPivotMatches rrLabel0004 rrCols0004 rrA0004 = true := by decide
theorem rrLinkedDet0004 : (rrSamplePivot rrLabel0004 rrCols0004).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0004 rrDet0004

def rrLabel0005 : RRLabel := (![0,0,0,0], ![0,0,1,2])
def rrCols0005 : Fin (rrRowCount (rrN rrLabel0005)) → Fin (rrColumnCount (rrN rrLabel0005)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 30 at hj; change j.val < 36; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0005 : rrPivotMatches rrLabel0005 rrCols0005 rrA0005 = true := by decide
theorem rrLinkedDet0005 : (rrSamplePivot rrLabel0005 rrCols0005).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0005 rrDet0005

def rrLabel0006 : RRLabel := (![0,0,0,0], ![0,0,2,0])
def rrCols0006 : Fin (rrRowCount (rrN rrLabel0006)) → Fin (rrColumnCount (rrN rrLabel0006)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 27 at hj; change j.val < 33; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0006 : rrPivotMatches rrLabel0006 rrCols0006 rrA0006 = true := by decide
theorem rrLinkedDet0006 : (rrSamplePivot rrLabel0006 rrCols0006).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0006 rrDet0006

def rrLabel0007 : RRLabel := (![0,0,0,0], ![0,0,2,1])
def rrCols0007 : Fin (rrRowCount (rrN rrLabel0007)) → Fin (rrColumnCount (rrN rrLabel0007)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 30 at hj; change j.val < 36; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0007 : rrPivotMatches rrLabel0007 rrCols0007 rrA0007 = true := by decide
theorem rrLinkedDet0007 : (rrSamplePivot rrLabel0007 rrCols0007).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0007 rrDet0007



def rrLabel0008 : RRLabel := (![0,0,0,0], ![0,0,2,2])
def rrCols0008 : Fin (rrRowCount (rrN rrLabel0008)) → Fin (rrColumnCount (rrN rrLabel0008)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 36 at hj; change j.val < 42; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0008 : rrPivotMatches rrLabel0008 rrCols0008 rrA0008 = true := by decide
theorem rrLinkedDet0008 : (rrSamplePivot rrLabel0008 rrCols0008).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0008 rrDet0008

def rrLabel0009 : RRLabel := (![0,0,0,0], ![0,1,0,0])
def rrCols0009 : Fin (rrRowCount (rrN rrLabel0009)) → Fin (rrColumnCount (rrN rrLabel0009)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 21 at hj; change j.val < 27; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0009 : rrPivotMatches rrLabel0009 rrCols0009 rrA0009 = true := by decide
theorem rrLinkedDet0009 : (rrSamplePivot rrLabel0009 rrCols0009).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0009 rrDet0009

def rrLabel0010 : RRLabel := (![0,0,0,0], ![0,1,0,1])
def rrCols0010 : Fin (rrRowCount (rrN rrLabel0010)) → Fin (rrColumnCount (rrN rrLabel0010)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 24 at hj; change j.val < 30; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0010 : rrPivotMatches rrLabel0010 rrCols0010 rrA0010 = true := by decide
theorem rrLinkedDet0010 : (rrSamplePivot rrLabel0010 rrCols0010).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0010 rrDet0010

def rrLabel0011 : RRLabel := (![0,0,0,0], ![0,1,0,2])
def rrCols0011 : Fin (rrRowCount (rrN rrLabel0011)) → Fin (rrColumnCount (rrN rrLabel0011)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 30 at hj; change j.val < 36; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0011 : rrPivotMatches rrLabel0011 rrCols0011 rrA0011 = true := by decide
theorem rrLinkedDet0011 : (rrSamplePivot rrLabel0011 rrCols0011).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0011 rrDet0011

def rrLabel0012 : RRLabel := (![0,0,0,0], ![0,1,1,0])
def rrCols0012 : Fin (rrRowCount (rrN rrLabel0012)) → Fin (rrColumnCount (rrN rrLabel0012)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 24 at hj; change j.val < 30; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0012 : rrPivotMatches rrLabel0012 rrCols0012 rrA0012 = true := by decide
theorem rrLinkedDet0012 : (rrSamplePivot rrLabel0012 rrCols0012).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0012 rrDet0012

def rrLabel0013 : RRLabel := (![0,0,0,0], ![0,1,1,1])
def rrCols0013 : Fin (rrRowCount (rrN rrLabel0013)) → Fin (rrColumnCount (rrN rrLabel0013)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 30 at hj; change j.val < 36; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0013 : rrPivotMatches rrLabel0013 rrCols0013 rrA0013 = true := by decide
theorem rrLinkedDet0013 : (rrSamplePivot rrLabel0013 rrCols0013).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0013 rrDet0013

def rrLabel0014 : RRLabel := (![0,0,0,0], ![0,1,1,2])
def rrCols0014 : Fin (rrRowCount (rrN rrLabel0014)) → Fin (rrColumnCount (rrN rrLabel0014)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 33 at hj; change j.val < 39; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0014 : rrPivotMatches rrLabel0014 rrCols0014 rrA0014 = true := by decide
theorem rrLinkedDet0014 : (rrSamplePivot rrLabel0014 rrCols0014).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0014 rrDet0014

def rrLabel0015 : RRLabel := (![0,0,0,0], ![0,1,2,0])
def rrCols0015 : Fin (rrRowCount (rrN rrLabel0015)) → Fin (rrColumnCount (rrN rrLabel0015)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 30 at hj; change j.val < 36; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0015 : rrPivotMatches rrLabel0015 rrCols0015 rrA0015 = true := by decide
theorem rrLinkedDet0015 : (rrSamplePivot rrLabel0015 rrCols0015).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0015 rrDet0015

def rrLabel0016 : RRLabel := (![0,0,0,0], ![0,1,2,1])
def rrCols0016 : Fin (rrRowCount (rrN rrLabel0016)) → Fin (rrColumnCount (rrN rrLabel0016)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 33 at hj; change j.val < 39; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0016 : rrPivotMatches rrLabel0016 rrCols0016 rrA0016 = true := by decide
theorem rrLinkedDet0016 : (rrSamplePivot rrLabel0016 rrCols0016).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0016 rrDet0016

def rrLabel0017 : RRLabel := (![0,0,0,0], ![0,1,2,2])
def rrCols0017 : Fin (rrRowCount (rrN rrLabel0017)) → Fin (rrColumnCount (rrN rrLabel0017)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 36 at hj; change j.val < 42; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0017 : rrPivotMatches rrLabel0017 rrCols0017 rrA0017 = true := by decide
theorem rrLinkedDet0017 : (rrSamplePivot rrLabel0017 rrCols0017).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0017 rrDet0017

def rrLabel0018 : RRLabel := (![0,0,0,0], ![0,2,0,0])
def rrCols0018 : Fin (rrRowCount (rrN rrLabel0018)) → Fin (rrColumnCount (rrN rrLabel0018)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 24 at hj; change j.val < 30; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0018 : rrPivotMatches rrLabel0018 rrCols0018 rrA0018 = true := by decide
theorem rrLinkedDet0018 : (rrSamplePivot rrLabel0018 rrCols0018).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0018 rrDet0018

def rrLabel0019 : RRLabel := (![0,0,0,0], ![0,2,0,1])
def rrCols0019 : Fin (rrRowCount (rrN rrLabel0019)) → Fin (rrColumnCount (rrN rrLabel0019)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 27 at hj; change j.val < 33; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0019 : rrPivotMatches rrLabel0019 rrCols0019 rrA0019 = true := by decide
theorem rrLinkedDet0019 : (rrSamplePivot rrLabel0019 rrCols0019).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0019 rrDet0019

def rrLabel0020 : RRLabel := (![0,0,0,0], ![0,2,0,2])
def rrCols0020 : Fin (rrRowCount (rrN rrLabel0020)) → Fin (rrColumnCount (rrN rrLabel0020)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 30 at hj; change j.val < 36; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0020 : rrPivotMatches rrLabel0020 rrCols0020 rrA0020 = true := by decide
theorem rrLinkedDet0020 : (rrSamplePivot rrLabel0020 rrCols0020).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0020 rrDet0020

def rrLabel0021 : RRLabel := (![0,0,0,0], ![0,2,1,0])
def rrCols0021 : Fin (rrRowCount (rrN rrLabel0021)) → Fin (rrColumnCount (rrN rrLabel0021)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 27 at hj; change j.val < 33; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0021 : rrPivotMatches rrLabel0021 rrCols0021 rrA0021 = true := by decide
theorem rrLinkedDet0021 : (rrSamplePivot rrLabel0021 rrCols0021).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0021 rrDet0021

def rrLabel0022 : RRLabel := (![0,0,0,0], ![0,2,1,1])
def rrCols0022 : Fin (rrRowCount (rrN rrLabel0022)) → Fin (rrColumnCount (rrN rrLabel0022)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 30 at hj; change j.val < 36; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0022 : rrPivotMatches rrLabel0022 rrCols0022 rrA0022 = true := by decide
theorem rrLinkedDet0022 : (rrSamplePivot rrLabel0022 rrCols0022).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0022 rrDet0022

def rrLabel0023 : RRLabel := (![0,0,0,0], ![0,2,1,2])
def rrCols0023 : Fin (rrRowCount (rrN rrLabel0023)) → Fin (rrColumnCount (rrN rrLabel0023)) :=
  fun j => ⟨j.val, by have hj := j.isLt; change j.val < 36 at hj; change j.val < 42; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrMatch0023 : rrPivotMatches rrLabel0023 rrCols0023 rrA0023 = true := by decide
theorem rrLinkedDet0023 : (rrSamplePivot rrLabel0023 rrCols0023).det ≠ 0 :=
  rrPivotMatches_det _ _ _ rrMatch0023 rrDet0023


/-- Mixed radix enumeration of the 1296 chart labels. -/
def rrIndexedLabel (k : Fin 1296) : RRLabel :=
  (![⟨k.val/81/8%2, Nat.mod_lt _ (by decide)⟩,
     ⟨k.val/81/4%2, Nat.mod_lt _ (by decide)⟩,
     ⟨k.val/81/2%2, Nat.mod_lt _ (by decide)⟩,
     ⟨k.val/81%2, Nat.mod_lt _ (by decide)⟩],
   ![⟨k.val/27%3, Nat.mod_lt _ (by decide)⟩,
     ⟨k.val/9%3, Nat.mod_lt _ (by decide)⟩,
     ⟨k.val/3%3, Nat.mod_lt _ (by decide)⟩,
     ⟨k.val%3, Nat.mod_lt _ (by decide)⟩])

def rrLabelIndex (b : RRLabel) : ℕ :=
  81*(8*(b.1 0).val+4*(b.1 1).val+2*(b.1 2).val+(b.1 3).val) +
  27*(b.2 0).val+9*(b.2 1).val+3*(b.2 2).val+(b.2 3).val

theorem rrLabelIndex_lt (b : RRLabel) : rrLabelIndex b < 1296 := by
  have h0 := (b.1 0).isLt
  have h1 := (b.1 1).isLt
  have h2 := (b.1 2).isLt
  have h3 := (b.1 3).isLt
  have h4 := (b.2 0).isLt
  have h5 := (b.2 1).isLt
  have h6 := (b.2 2).isLt
  have h7 := (b.2 3).isLt
  unfold rrLabelIndex
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rrIndexedLabel_roundtrip :
    ∀ b : RRLabel, rrIndexedLabel ⟨rrLabelIndex b,rrLabelIndex_lt b⟩ = b := by decide

theorem rrIndexedLabel_surjective : Function.Surjective rrIndexedLabel := by
  intro b
  exact ⟨⟨rrLabelIndex b,rrLabelIndex_lt b⟩,rrIndexedLabel_roundtrip b⟩

theorem rrAllLabels_of_indexed (P : RRLabel → Prop)
    (h : ∀ k : Fin 1296, P (rrIndexedLabel k)) : ∀ b, P b := by
  intro b
  obtain ⟨k,hk⟩ := rrIndexedLabel_surjective b
  rw [← hk]
  exact h k


def rrHasSamplePivot (b : RRLabel) : Prop :=
  ∃ cols : Fin (rrRowCount (rrN b)) → Fin (rrColumnCount (rrN b)),
    (rrSamplePivot b cols).det ≠ 0

theorem rrHasSamplePivot_zero : rrHasSamplePivot rrZeroLabel := by
  refine ⟨fun j => ⟨j.val, by have hj := j.isLt; unfold rrRowCount at hj; unfold rrColumnCount; omega⟩, ?_⟩
  exact rrZeroChartPivot_det

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rrFirst24Indexed (k : Fin 24) :
    rrHasSamplePivot (rrIndexedLabel ⟨k.val, by have h := k.isLt; omega⟩) := by
  fin_cases k
  · exact rrHasSamplePivot_zero
  · exact ⟨rrCols0001, rrLinkedDet0001⟩
  · exact ⟨rrCols0002, rrLinkedDet0002⟩
  · exact ⟨rrCols0003, rrLinkedDet0003⟩
  · exact ⟨rrCols0004, rrLinkedDet0004⟩
  · exact ⟨rrCols0005, rrLinkedDet0005⟩
  · exact ⟨rrCols0006, rrLinkedDet0006⟩
  · exact ⟨rrCols0007, rrLinkedDet0007⟩
  · exact ⟨rrCols0008, rrLinkedDet0008⟩
  · exact ⟨rrCols0009, rrLinkedDet0009⟩
  · exact ⟨rrCols0010, rrLinkedDet0010⟩
  · exact ⟨rrCols0011, rrLinkedDet0011⟩
  · exact ⟨rrCols0012, rrLinkedDet0012⟩
  · exact ⟨rrCols0013, rrLinkedDet0013⟩
  · exact ⟨rrCols0014, rrLinkedDet0014⟩
  · exact ⟨rrCols0015, rrLinkedDet0015⟩
  · exact ⟨rrCols0016, rrLinkedDet0016⟩
  · exact ⟨rrCols0017, rrLinkedDet0017⟩
  · exact ⟨rrCols0018, rrLinkedDet0018⟩
  · exact ⟨rrCols0019, rrLinkedDet0019⟩
  · exact ⟨rrCols0020, rrLinkedDet0020⟩
  · exact ⟨rrCols0021, rrLinkedDet0021⟩
  · exact ⟨rrCols0022, rrLinkedDet0022⟩
  · exact ⟨rrCols0023, rrLinkedDet0023⟩

end Multicubes
