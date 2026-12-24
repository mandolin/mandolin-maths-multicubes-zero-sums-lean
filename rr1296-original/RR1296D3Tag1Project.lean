import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import PinnedD3ShapeExtract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import RR1296D2Labels
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace RR1296D3RemainderScale
open Polynomial

variable {K : Type*} [Field K]

theorem scaled_remainder (p D : Polynomial K) (c s w : K)
    (hc : c ≠ 0) (hs : s ≠ 0) (hw : w ≠ 0)
    (hD : D.Monic) (hDm : (C s * D.comp (C c * X)).Monic) :
    (C w * p.comp (C c * X)) %ₘ (C s * D.comp (C c * X)) =
      C w * (p %ₘ D).comp (C c * X) := by
  let x := C c * X
  let r := (p %ₘ D).comp x
  let q := (p /ₘ D).comp x
  have hsum : r + D.comp x * q = p.comp x := by
    dsimp [r,q]
    rw [← mul_comp,← add_comp,modByMonic_add_div]
  have hsc : C s * C (w/s) = C w := by
    rw [← map_mul]
    congr 1
    rw [mul_comm,div_mul_cancel₀ _ hs]
  have heq : C w*r + (C s*D.comp x)*(C (w/s)*q) = C w*p.comp x := by
    calc
      _ = C w*r + (C s*C (w/s))*(D.comp x*q) := by ac_rfl
      _ = C w*p.comp x := by rw [hsc,← mul_add,hsum]
  have hx : 0 < x.degree := by
    dsimp [x]
    rw [degree_C_mul_X hc]
    decide
  have hdeg : (C w*r).degree < (C s*D.comp x).degree := by
    rw [degree_C_mul hw,degree_C_mul hs]
    dsimp [r]
    rw [degree_comp hx,degree_comp hx]
    dsimp [x]
    rw [degree_C_mul_X hc,mul_one,mul_one]
    exact degree_modByMonic_lt _ hD
  exact (div_modByMonic_unique (C (w/s)*q) (C w*r) hDm ⟨heq,hdeg⟩).2

theorem scaled_remainder_coeff (p D : Polynomial K) (c s w : K)
    (hc : c ≠ 0) (hs : s ≠ 0) (hw : w ≠ 0)
    (hD : D.Monic) (hDm : (C s * D.comp (C c * X)).Monic) (h : Nat) :
    ((C w * p.comp (C c * X)) %ₘ (C s * D.comp (C c * X))).coeff h =
      w * (p %ₘ D).coeff h * c^h := by
  rw [scaled_remainder p D c s w hc hs hw hD hDm,coeff_C_mul,comp_C_mul_X_coeff,mul_assoc]

theorem scaled_monomial (z : Polynomial K) (a b : Nat) (h2 : (2:K) ≠ 0) :
    X^a * (C (32:K) * z.comp (C (2:K)⁻¹ * X))^b =
      C ((2:K)^a*(32:K)^b) * (X^a*z^b).comp (C (2:K)⁻¹ * X) := by
  simp only [mul_comp,pow_comp,X_comp,mul_pow,← C_pow,map_mul]
  have hcancel : C ((2:K)^a) * C (((2:K)⁻¹)^a) = 1 := by
    rw [← map_mul,← mul_pow,mul_inv_cancel₀ h2,one_pow,C_1]
  calc
    _ = X^a * (C ((32:K)^b) * (z.comp (C (2:K)⁻¹ * X))^b) := rfl
    _ = _ := by
      rw [show C ((2:K)^a) * C ((32:K)^b) * (C (((2:K)⁻¹)^a) * X^a *
        (z.comp (C (2:K)⁻¹ * X))^b) =
        (C ((2:K)^a)*C (((2:K)⁻¹)^a)) *
          (X^a * (C ((32:K)^b) * (z.comp (C (2:K)⁻¹ * X))^b)) by ac_rfl,
        hcancel,one_mul]

theorem physical_variable_row_coeff (D z : Polynomial K) (d a b h : Nat)
    (h2 : (2:K) ≠ 0) (hD : D.Monic)
    (hDm : (C ((2:K)^d) * D.comp (C (2:K)⁻¹ * X)).Monic) :
    ((X^a * (C (32:K) * z.comp (C (2:K)⁻¹ * X))^b) %ₘ
      (C ((2:K)^d) * D.comp (C (2:K)⁻¹ * X))).coeff h =
      ((2:K)⁻¹)^h * ((X^a*z^b) %ₘ D).coeff h * ((2:K)^a*(32:K)^b) := by
  rw [scaled_monomial z a b h2]
  have h32 : (32:K) ≠ 0 := by
    rw [show (32:K)=(2:K)^5 by norm_num]
    exact pow_ne_zero _ h2
  rw [scaled_remainder_coeff _ _ _ _ _ (inv_ne_zero h2) (pow_ne_zero _ h2)
    (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h32)) hD hDm]
  simp only [mul_assoc,mul_left_comm,mul_comm]

end RR1296D3RemainderScale

namespace RR1296D3PhysicalFibers
open Multicubes Polynomial
variable {K : Type*} [Field K]

noncomputable def physD (y : Fin 4 → K) (g : Fin 4) : Polynomial K :=
  if g.val=0 then X^3 + C (8*y 0)
  else if g.val=1 then X^3 + C (8*(y 1)⁻¹)
  else if g.val=2 then X^6 + C (16*y 2)*X^3 + C 64
  else X^6 + C (-64*(1-4*(y 3+2)⁻¹))

noncomputable def physZ (x y : Fin 4 → K) (g : Fin 4) : Polynomial K :=
  if g.val=0 then C (32*x 0)
  else if g.val=1 then C (-8*x 1)*X^2
  else if g.val=2 then C (8*(x 2)⁻¹*y 2)*X + C ((x 2)⁻¹)*X^4
  else C (-2*x 3*(y 3+2)⁻¹*(1-4*(y 3+2)⁻¹)⁻¹)*X^4

theorem physD_scaled (y : Fin 4 → K) (g : Fin 4)
    (h2 : (2:K) ≠ 0) (hy : y 3 + 2 ≠ 0) :
    physD y g = C ((2:K)^(rrVariableRows g)) *
      (rrVariableDivisor y g).comp (C (2:K)⁻¹*X) := by
  apply Polynomial.ext
  intro k
  rw [coeff_C_mul,comp_C_mul_X_coeff]
  fin_cases g
  all_goals
    simp [physD,rrVariableRows,rrVariableDivisor,coeff_X_pow,coeff_C,coeff_C_mul,mul_assoc,coeff_one]
    split_ifs <;> try subst_vars <;> try omega <;> simp_all [coeff_C_mul,coeff_X_pow,coeff_one,mul_assoc]
  all_goals simp only [zero_add,add_zero,zero_sub,sub_zero,neg_zero,mul_zero,zero_mul,pow_zero,inv_one,mul_one,one_mul]
  all_goals try field_simp [h2,hy,add_comm]
  all_goals ring_nf
  all_goals
    have hy' : (2:K)+y 3 ≠ 0 := by simpa [add_comm] using hy
    calc
      _ = ((128-y 3*64)*(2+y 3))*(2+y 3)⁻¹ := by
        rw [mul_assoc,mul_inv_cancel₀ hy',mul_one]
      _ = _ := by ring

theorem physZ_first_two (x y : Fin 4 → K) (g : Fin 4) (hg : g.val < 2)
    (h2 : (2:K) ≠ 0) :
    physZ x y g = C (32:K) * (rrVariableZ x y g).comp (C (2:K)⁻¹*X) := by
  have hg' : g=0 ∨ g=1 := by
    by_cases H : g.val=0
    · exact Or.inl (Fin.ext H)
    · exact Or.inr (Fin.ext (by omega))
  rcases hg' with rfl|rfl
  · simp [physZ,rrVariableZ,C_comp,← map_mul]
  · apply Polynomial.ext
    intro k
    rw [coeff_C_mul,comp_C_mul_X_coeff]
    simp [physZ,rrVariableZ,coeff_C_mul,coeff_X_pow,mul_assoc,coeff_one]
    split_ifs <;> try subst_vars <;> try omega <;> simp_all [coeff_C_mul,coeff_X_pow,mul_assoc]
    all_goals try field_simp [h2]
    all_goals ring

end RR1296D3PhysicalFibers

namespace RR1296D3ZRest
open Multicubes Polynomial
variable {K : Type*} [Field K]

private theorem lower_deg (y : K) :
    (C (2*y)*X^3 + 1 : Polynomial K).degree < 6 := by
  change (C (2*y)*X^3 + 1 : Polynomial K).degree < ((6:Nat):WithBot Nat)
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_one,if_neg (show j≠3 by omega),
    if_neg (show j≠0 by omega),mul_zero,add_zero]

private theorem d2_monic (y : K) : (X^6+C (2*y)*X^3+1 : Polynomial K).Monic := by
  rw [add_assoc]
  exact monic_X_pow_add (lower_deg y)

private theorem d2_degree (y : K) : (X^6+C (2*y)*X^3+1 : Polynomial K).degree=6 := by
  rw [add_assoc,degree_add_eq_left_of_degree_lt]
  · simp
  · rw [degree_X_pow]
    exact lower_deg y

theorem rem_mixed6 (A y : K) :
    (C A*(X^6-1)*(X^4+C (2*y)*X)) %ₘ (X^6+C (2*y)*X^3+1) =
      C (-2*A)*(X^4+C y*X) := by
  apply (div_modByMonic_unique (C A*X^4) _ (d2_monic y) _).2
  constructor
  · simp only [map_mul,map_neg,map_ofNat]
    ring
  · rw [d2_degree]
    change (C (-2*A)*(X^4+C y*X)).degree < ((6:Nat):WithBot Nat)
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    simp only [coeff_C_mul,coeff_add,coeff_X_pow,coeff_X,if_neg (show j≠4 by omega),
      if_neg (show 1≠j by omega),mul_zero,add_zero]

theorem rem_pure6 (A d : K) :
    (C A*(X^6-1)*X^4) %ₘ (X^6+C d) =
      C (-A*(1+d))*X^4 := by
  apply (div_modByMonic_unique (C A*X^4) _ (monic_X_pow_add_C d (by decide : 6≠0)) _).2
  constructor
  · simp only [map_mul,map_neg,map_add,map_one]
    ring
  · rw [degree_X_pow_add_C (by decide : 0<6),degree_lt_iff_coeff_zero]
    intro j hj
    simp only [coeff_C_mul,coeff_X_pow,if_neg (show j≠4 by omega),mul_zero]

theorem original_z2_reduced (x y : Fin 4 → K) :
    rrVariableZ x y (2:Fin 4) =
      C (-2*(-(x 2)⁻¹/4))*(X^4+C (y 2)*X) := by
  have hh : C ((x 2)⁻¹) * rrBottom * rrInverseXsq (2*y 2) (1:K) =
      C (-(x 2)⁻¹/4)*(X^6-1)*(X^4+C (2*y 2)*X) := by
    simp [rrBottom,rrInverseXsq,div_eq_mul_inv,map_mul,map_neg]
    ring
  change (C ((x 2)⁻¹) * rrBottom * rrInverseXsq (2*y 2) (1:K)) %ₘ
      (X^6+C (2*y 2)*X^3+1) = _
  rw [hh,rem_mixed6]

theorem original_z3_reduced (x y : Fin 4 → K) :
    let d : K := (2-y 3)/(2+y 3)
    rrVariableZ x y (3:Fin 4) = C (-(-(x 3)*d⁻¹/4)*(1+d))*X^4 := by
  dsimp
  let d : K := (2-y 3)/(2+y 3)
  have hh : C (x 3) * rrBottom * rrInverseXsq (0:K) d =
      C (-(x 3)*d⁻¹/4)*(X^6-1)*X^4 := by
    simp [rrBottom,rrInverseXsq,div_eq_mul_inv,map_mul,map_neg]
    ring
  change (C (x 3)*rrBottom*rrInverseXsq (0:K) d) %ₘ (X^6+C d) = _
  rw [hh,rem_pure6]

noncomputable def physicalZ2 (x y : Fin 4 → K) : Polynomial K :=
    C (8*(x 2)⁻¹*y 2)*X + C ((x 2)⁻¹)*X^4

noncomputable def physicalZ3 (x y : Fin 4 → K) : Polynomial K :=
    C (-2*x 3*(y 3+2)⁻¹*(1-4*(y 3+2)⁻¹)⁻¹)*X^4

theorem actual_physical_z2_scaled (x y : Fin 4 → K) (h2 : (2:K) ≠ 0) :
    physicalZ2 x y = C (32:K) * (rrVariableZ x y (2:Fin 4)).comp (C (2:K)⁻¹*X) := by
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K)=(2:K)^2 by norm_num]
    exact pow_ne_zero _ h2
  rw [original_z2_reduced]
  apply Polynomial.ext
  intro j
  rw [coeff_C_mul,comp_C_mul_X_coeff]
  simp only [physicalZ2,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  split_ifs <;> try subst_vars <;> try omega
  all_goals simp only [zero_add,add_zero,zero_mul,mul_zero,one_mul,mul_one]
  all_goals try field_simp [h2,h4]
  all_goals ring

theorem actual_physical_z3_scalar (x y : Fin 4 → K)
    (h2 : (2:K) ≠ 0) (hy : y 3 + 2 ≠ 0) :
    let d : K := (2-y 3)/(2+y 3);
    let f : K := 1-4*(y 3+2)⁻¹;
    -(-(x 3)*d⁻¹/4)*(1+d) = -x 3*(y 3+2)⁻¹*f⁻¹ := by
  dsimp
  let d : K := (2-y 3)/(2+y 3)
  let f : K := 1-4*(y 3+2)⁻¹
  change -(-(x 3)*d⁻¹/4)*(1+d) = -x 3*(y 3+2)⁻¹*f⁻¹
  have hd : d = -f := by
    dsimp [d,f]
    rw [show (2:K)+y 3=y 3+2 by ring, div_eq_mul_inv]
    calc
      _ = (4-(y 3+2))*(y 3+2)⁻¹ := by ring
      _ = _ := by rw [sub_mul,mul_inv_cancel₀ hy]; ring
  have hsum : 1+d = 4*(y 3+2)⁻¹ := by
    rw [hd]
    dsimp [f]
    ring
  rw [hsum,hd,inv_neg]
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K)=(2:K)^2 by norm_num]
    exact pow_ne_zero _ h2
  field_simp [h4] <;> ring

theorem actual_physical_z3_scaled (x y : Fin 4 → K)
    (h2 : (2:K) ≠ 0) (hy : y 3+2 ≠ 0) :
    physicalZ3 x y = C (32:K) * (rrVariableZ x y (3:Fin 4)).comp (C (2:K)⁻¹*X) := by
  rw [original_z3_reduced]
  rw [show -(-(x 3)*((2-y 3)/(2+y 3))⁻¹/4)*(1+(2-y 3)/(2+y 3)) =
    -x 3*(y 3+2)⁻¹*(1-4*(y 3+2)⁻¹)⁻¹ from actual_physical_z3_scalar x y h2 hy]
  apply Polynomial.ext
  intro j
  rw [coeff_C_mul,comp_C_mul_X_coeff]
  simp only [physicalZ3,coeff_C_mul,coeff_X_pow]
  split_ifs <;> try subst_vars
  all_goals simp only [zero_mul,mul_zero,mul_one]
  all_goals try field_simp [h2]
  all_goals ring

theorem actual_inverse_residue (q : Nat) [Fact q.Prime] (x a t : Int)
    (h : x*a=1+(q:Int)*t) : (a : ZMod q) = (x:ZMod q)⁻¹ := by
  have hmul : (x:ZMod q)*(a:ZMod q)=1 := by
    have hh := congrArg (fun z : Int => (z : ZMod q)) h
    simpa only [Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,
      ZMod.natCast_self,zero_mul,add_zero] using hh
  have hx : (x:ZMod q) ≠ 0 := by
    intro hh
    rw [hh,zero_mul] at hmul
    exact zero_ne_one hmul
  calc
    _ = (x:ZMod q)⁻¹*((x:ZMod q)*(a:ZMod q)) := by
      rw [← mul_assoc,inv_mul_cancel₀ hx,one_mul]
    _ = _ := by rw [hmul,mul_one]

end RR1296D3ZRest
namespace RR1296D3ActualActiveRows
open Multicubes Polynomial RR1296D3PhysicalFibers RR1296D3ZRest RR1296D3RemainderScale
variable {K : Type*} [Field K]

private theorem monic_tail6 (a b : K) :
    (C a*X^3 + C b : Polynomial K).degree < ((6:Nat):WithBot Nat) := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,if_neg (show j≠3 by omega),
      if_neg (show j≠0 by omega),mul_zero,add_zero]

private theorem monic_three_term (a b : K) :
    (X^6+C a*X^3+C b : Polynomial K).Monic := by
  rw [add_assoc]
  exact monic_X_pow_add (monic_tail6 a b)

theorem actual_original_D_monic (y : Fin 4 → K) (g : Fin 4) :
    (rrVariableDivisor y g).Monic := by
  fin_cases g
  · exact monic_X_pow_add_C _ (by decide : 3≠0)
  · exact monic_X_pow_add_C _ (by decide : 3≠0)
  · exact d2_monic (y 2)
  · exact monic_X_pow_add_C _ (by decide : 6≠0)

theorem active_physical_D_monic (y : Fin 4 → K) (g : Fin 4) :
    (physD y g).Monic := by
  fin_cases g
  · exact monic_X_pow_add_C _ (by decide : 3≠0)
  · exact monic_X_pow_add_C _ (by decide : 3≠0)
  · exact monic_three_term _ _
  · exact monic_X_pow_add_C _ (by decide : 6≠0)

theorem actual_all_physical_Z_scaled (x y : Fin 4 → K) (g : Fin 4)
    (h2 : (2:K) ≠ 0) (hy : y 3+2 ≠ 0) :
    physZ x y g = C (32:K) * (rrVariableZ x y g).comp (C (2:K)⁻¹*X) := by
  fin_cases g
  · exact physZ_first_two x y 0 (by decide) h2
  · exact physZ_first_two x y 1 (by decide) h2
  · exact actual_physical_z2_scaled x y h2
  · exact actual_physical_z3_scaled x y h2 hy

theorem actual_all_four_active_rows_scale (x y : Fin 4 → K) (g : Fin 4) (a b h : Nat)
    (h2 : (2:K) ≠ 0) (hy : y 3+2 ≠ 0) :
    ((X^a*(physZ x y g)^b) %ₘ physD y g).coeff h =
      ((2:K)⁻¹)^h * rrVariableJet y (rrVariableZ x y) g h a b * ((2:K)^a*(32:K)^b) := by
  have hD := actual_original_D_monic y g
  have hDm := active_physical_D_monic y g
  rw [physD_scaled y g h2 hy] at hDm
  rw [physD_scaled y g h2 hy,actual_all_physical_Z_scaled x y g h2 hy]
  exact physical_variable_row_coeff _ _ _ _ _ _ h2 hD hDm

end RR1296D3ActualActiveRows
namespace RR1296D3RawNormalize
open Multicubes Polynomial RR1296D3PhysicalFibers RR1296D3ActualActiveRows
open scoped BigOperators
variable {K : Type*} [Field K]

private theorem physD_degree (y : Fin 4 → K) (g : Fin 4) :
    (physD y g).degree = ((rrVariableRows g : Nat) : WithBot Nat) := by
  fin_cases g
  · exact degree_X_pow_add_C (by decide : 0<3) _
  · exact degree_X_pow_add_C (by decide : 0<3) _
  · change (X^6+C (16*y 2)*X^3+C (64:K)).degree = ((6:Nat):WithBot Nat)
    rw [add_assoc,degree_add_eq_left_of_degree_lt]
    · simp
    · rw [degree_X_pow]
      exact monic_tail6 _ _
  · exact degree_X_pow_add_C (by decide : 0<6) _

theorem actual_raw_z_already_reduced (x y : Fin 4 → K) (g : Fin 4) :
    physZ x y g %ₘ physD y g = physZ x y g := by
  apply (modByMonic_eq_self_iff (active_physical_D_monic y g)).2
  rw [physD_degree,degree_lt_iff_coeff_zero]
  intro j hj
  fin_cases g
  · change 3 ≤ j at hj
    change (C (32*x 0)).coeff j = 0
    simp only [coeff_C,if_neg (show j≠0 by omega)]
  · change 3 ≤ j at hj
    change (C (-8*x 1)*X^2).coeff j = 0
    simp only [coeff_C_mul,coeff_X_pow,if_neg (show j≠2 by omega),mul_zero]
  · change 6 ≤ j at hj
    change (C (8*(x 2)⁻¹*y 2)*X+C ((x 2)⁻¹)*X^4).coeff j = 0
    simp only [coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,if_neg (show 1≠j by omega),
      if_neg (show j≠4 by omega),mul_zero,add_zero]
  · change 6 ≤ j at hj
    change (C (-2*x 3*(y 3+2)⁻¹*(1-4*(y 3+2)⁻¹)⁻¹)*X^4).coeff j = 0
    simp only [coeff_C_mul,coeff_X_pow,if_neg (show j≠4 by omega),mul_zero]

theorem actual_source_all_four_rows_scale (x y : Fin 4 → K) (g : Fin 4) (a b h : Nat)
    (h2 : (2:K) ≠ 0) (hy : y 3+2 ≠ 0) :
    ((X^a*((physZ x y g) %ₘ physD y g)^b) %ₘ physD y g).coeff h =
      ((2:K)⁻¹)^h * rrVariableJet y (rrVariableZ x y) g h a b * ((2:K)^a*(32:K)^b) := by
  rw [actual_raw_z_already_reduced]
  exact actual_all_four_active_rows_scale x y g a b h h2 hy

theorem rooted_denominator_nonzero {n : Nat} (r : Fin n → K) (ex : Fin n → Nat)
    (hr : ∀ i, r i ≠ 0) : (∏ i, r i ^ ex i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hr i))

-- Source L(n,den) denotes n/D. unit(A) returns L(1,[A]); inverse returns
-- u*(eta*D), u*(-xi), for A=eta*n+xi*q.
theorem source_localized_inverse_identity (n D eta xi q : K)
    (hD : D ≠ 0) (hA : eta*n+xi*q ≠ 0) :
    ((eta*n+xi*q)⁻¹*(eta*D)) * (n/D) =
      1 + q*((eta*n+xi*q)⁻¹*(-xi)) := by
  field_simp [hD,hA]
  <;> ring

theorem source_localized_inverse_residue (q : Nat) [Fact q.Prime]
    (n D eta xi : ZMod q)
    (hD : D ≠ 0) (hA : eta*n+xi*(q:ZMod q) ≠ 0) :
    (eta*n+xi*(q:ZMod q))⁻¹*(eta*D) = (n/D)⁻¹ := by
  have hm := source_localized_inverse_identity n D eta xi (q:ZMod q) hD hA
  rw [ZMod.natCast_self,zero_mul,add_zero] at hm
  have hx : n/D ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hm
    exact zero_ne_one hm
  calc
    _ = ((eta*n+xi*(q:ZMod q))⁻¹*(eta*D)) * (n/D) * (n/D)⁻¹ := by
      rw [mul_assoc,mul_inv_cancel₀ hx,mul_one]
    _ = _ := by
      have hm' := source_localized_inverse_identity n D eta xi (q:ZMod q) hD hA
      rw [ZMod.natCast_self,zero_mul,add_zero] at hm'
      have hmul : ((eta*n+xi*(q:ZMod q))⁻¹*(eta*D)) * (n/D)=1 := by
        simpa using hm'
      rw [hmul,one_mul]

end RR1296D3RawNormalize

namespace RR1296D3Tag1Production
open Multicubes
open scoped BigOperators

def tag1 : RRLabel := (fun _ => 0, ![0,0,0,1])

theorem tag1_original_height : rrN tag1 = 11 := by decide
theorem tag1_fixed_weight : rrWeight tag1 + rrL tag1 = 6 := by decide
theorem tag1_chart_shape : rrRowCount (rrN tag1) = 24 ∧ rrColumnCount (rrN tag1) = 30 := by decide

def J0 : Fin 6 → Fin 30 := ![0,1,2,3,4,12]
def keep : Fin 24 → Fin 30 :=
  ![5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]

theorem tag1_partition_bijective : Function.Bijective (Sum.elim J0 keep) := by
  constructor
  · change ∀ a b : Fin 6 ⊕ Fin 24, Sum.elim J0 keep a = Sum.elim J0 keep b → a=b
    decide
  · change ∀ a : Fin 30, ∃ b : Fin 6 ⊕ Fin 24, Sum.elim J0 keep b = a
    decide

noncomputable def actualFixedSplit : Fin 6 ⊕ Fin 24 ≃ Fin 30 :=
  Equiv.ofBijective (Sum.elim J0 keep) tag1_partition_bijective

theorem tag1_fixed_entry (i : Fin 6) : actualFixedSplit (Sum.inl i) = J0 i := rfl
theorem tag1_kept_entry (i : Fin 24) : actualFixedSplit (Sum.inr i) = keep i := rfl

theorem tag1_kept_order : ∀ i j : Fin 24, i.val < j.val → (keep i).val < (keep j).val := by decide

def leading18 (i : Fin 18) : Fin 24 := ⟨i.val, by omega⟩
def free6 (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩

theorem tag1_final_free_original (i : Fin 6) :
    (keep (free6 i)).val = 24+i.val := by
  revert i
  decide

def productionColumnScales : Fin 24 → Nat :=
  ![32,64,128,256,512,1024,2048,64,128,256,512,1024,2048,4096,8192,16384,
    1024,2048,4096,8192,16384,32768,65536,131072]

def originalW (j : Fin 30) : Nat :=
  let m := (rrMonomials (rrN tag1)).getD j.val (0,0)
  2^m.1 * 32^m.2

theorem tag1_production_scale_exact (k : Fin 24) :
    productionColumnScales k = originalW (keep k) := by
  revert k
  decide

def fixedRowDenominator : Fin 6 → Nat := ![32,32,32,32,1,1]

theorem actual_fixed_row_list : (rrChartRows tag1).take 6 =
    [(7,0),(7,1),(7,2),(7,3),(8,0),(8,1)] := by decide

theorem selected_q_two_nonzero (q : Nat) (hq : q % 36 = 5) : (2 : ZMod q) ≠ 0 := by
  change (↑(2:Nat) : ZMod q) ≠ 0
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

theorem tag1_scales_nonzero (q : Nat) [Fact q.Prime] (hq : q % 36 = 5) :
    ∀ k : Fin 24, (productionColumnScales k : ZMod q) ≠ 0 := by
  intro k
  rw [tag1_production_scale_exact]
  simp only [originalW,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h2 := selected_q_two_nonzero q hq
  have h32 : (32 : ZMod q) ≠ 0 := by
    rw [show (32 : ZMod q) = (2 : ZMod q)^5 by norm_num]
    exact pow_ne_zero _ h2
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h32)

theorem tag1_fixed_denominator_nonzero (q : Nat) [Fact q.Prime] (hq : q % 36 = 5)
    (r : Fin 6) : (fixedRowDenominator r : ZMod q) ≠ 0 := by
  have h32 : (32 : ZMod q) ≠ 0 := by
    rw [show (32 : ZMod q) = (2 : ZMod q)^5 by norm_num]
    exact pow_ne_zero _ (selected_q_two_nonzero q hq)
  fin_cases r <;> simp [fixedRowDenominator,h32]

end RR1296D3Tag1Production

namespace RR1296D3ThinPhysical
open Matrix
open scoped BigOperators

variable {K : Type*} [Field K]
variable {I J N : Type*} [Fintype J]

def scaleRowsCols (M : Matrix I J K) (t : I → K) (c : J → K) : Matrix I J K :=
  fun i j => t i * M i j * c j

def scaleFixedBasis (B : Matrix J N K) (c : J → K) (ret : N → J) : Matrix J N K :=
  fun j k => (c j)⁻¹ * B j k * c (ret k)

theorem scale_fixed_basis_kept [DecidableEq N]
    (B : Matrix J N K) (c : J → K) (ret : N → J)
    (hc : ∀ j, c j ≠ 0) (hB : ∀ i j, B (ret i) j = if i=j then 1 else 0) :
    ∀ i j, scaleFixedBasis B c ret (ret i) j = if i=j then 1 else 0 := by
  intro i j
  unfold scaleFixedBasis
  rw [hB]
  by_cases e : i=j
  · subst j
    simp [hc]
  · simp [e]

theorem scaled_product_entries
    (M : Matrix I J K) (B : Matrix J N K)
    (t : I → K) (c : J → K) (ret : N → J) (hc : ∀ j, c j ≠ 0) :
    ∀ i k, (scaleRowsCols M t c * scaleFixedBasis B c ret) i k =
      t i * (M * B) i k * c (ret k) := by
  intro i k
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change (t i * M i j * c j) * ((c j)⁻¹ * B j k * c (ret k)) =
    t i * (M i j * B j k) * c (ret k)
  calc
    _ = (t i * M i j) * (c j * (c j)⁻¹) * B j k * c (ret k) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ (hc j)]; simp [mul_assoc]

theorem scale_fixed_basis_kernel
    (F : Matrix I J K) (B : Matrix J N K) (t : I → K)
    (c : J → K) (ret : N → J) (hc : ∀ j, c j ≠ 0)
    (hF : F * B = 0) :
    scaleRowsCols F t c * scaleFixedBasis B c ret = 0 := by
  ext i k
  rw [scaled_product_entries _ _ _ _ _ hc,hF]
  simp

theorem same_choice_prescribed_minor [Fintype I] [DecidableEq I]
    (V : Matrix I J K) (B : Matrix J N K)
    (t : I → K) (c : J → K) (ret : N → J) (lead : I → N)
    (hc : ∀ j, c j ≠ 0) :
    ((scaleRowsCols V t c * scaleFixedBasis B c ret).submatrix id lead).det =
      (∏ i : I, t i) * ((V*B).submatrix id lead).det * ∏ i : I, c (ret (lead i)) := by
  classical
  have hM : (scaleRowsCols V t c * scaleFixedBasis B c ret).submatrix id lead =
      diagonal t * ((V*B).submatrix id lead) * diagonal (fun i => c (ret (lead i))) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact scaled_product_entries V B t c ret hc i (lead j)
  rw [hM,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]

theorem same_choice_prescribed_minor_nonzero [Fintype I] [DecidableEq I]
    (V : Matrix I J K) (B : Matrix J N K)
    (t : I → K) (c : J → K) (ret : N → J) (lead : I → N)
    (hc : ∀ j, c j ≠ 0) (ht : ∀ i, t i ≠ 0)
    (hdet : ((V*B).submatrix id lead).det ≠ 0) :
    ((scaleRowsCols V t c * scaleFixedBasis B c ret).submatrix id lead).det ≠ 0 := by
  rw [same_choice_prescribed_minor _ _ _ _ _ _ hc]
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => ht i)) hdet)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => hc (ret (lead i))))

def leading18Of24 (i : Fin 18) : Fin 24 := ⟨i.val, lt_trans i.isLt (by decide)⟩
theorem leading18Of24_val (i : Fin 18) : (leading18Of24 i).val = i.val := rfl

end RR1296D3ThinPhysical
namespace RR1296D3Tag1ActualProjection
open Multicubes Polynomial Matrix RR1296D3Tag1Production RR1296D3PhysicalFibers
open RR1296D3RawNormalize RR1296D3ThinPhysical
open scoped BigOperators
variable {K : Type*} [Field K]

def activeDescriptor (r : Fin 18) : Nat × Nat :=
  (rrChartRows tag1).getD (6+r.val) (0,0)

theorem activeDescriptor_valid (r : Fin 18) :
    9 ≤ (activeDescriptor r).1 ∧ (activeDescriptor r).1-9 < 4 := by
  revert r
  decide

def activeG (r : Fin 18) : Fin 4 :=
  ⟨(activeDescriptor r).1-9,(activeDescriptor_valid r).2⟩

def columnPair (j : Fin 30) : Nat × Nat :=
  (rrMonomials (rrN tag1)).getD j.val (0,0)

noncomputable def originalV (u i : K) (x y : Fin 4 → K) : Matrix (Fin 18) (Fin 30) K :=
  fun r j => rrChartEntry u i x y (rrN tag1) (activeDescriptor r) (columnPair j)

theorem originalV_source_chart (u i : K) (x y : Fin 4 → K) (r : Fin 18) (j : Fin 30) :
    originalV u i x y r j = rrChartMatrix u i x y tag1
      ⟨6+r.val, by change 6+r.val<24; omega⟩ ⟨j.val,j.isLt⟩ := rfl

theorem originalV_active (u i : K) (x y : Fin 4 → K) (r : Fin 18) (j : Fin 30) :
    originalV u i x y r j =
      rrVariableJet y (rrVariableZ x y) (activeG r) (activeDescriptor r).2 (columnPair j).1 (columnPair j).2 := by
  unfold originalV rrChartEntry activeG
  rw [dif_neg (not_lt.mpr (activeDescriptor_valid r).1),dif_pos (activeDescriptor_valid r).2]

noncomputable def physicalV (x y : Fin 4 → K) : Matrix (Fin 18) (Fin 30) K :=
  fun r j => ((X^(columnPair j).1 * ((physZ x y (activeG r)) %ₘ physD y (activeG r))^(columnPair j).2) %ₘ
      physD y (activeG r)).coeff (activeDescriptor r).2

noncomputable def W (j : Fin 30) : K := (originalW j : K)
noncomputable def cs (k : Fin 24) : K := (productionColumnScales k : K)
noncomputable def rowscale (r : Fin 18) : K := ((2:K)⁻¹)^(activeDescriptor r).2

theorem originalW_eq (j : Fin 30) : W (K:=K) j = (2:K)^(columnPair j).1*(32:K)^(columnPair j).2 := by
  simp [W,originalW,columnPair]

theorem originalW_ne_zero (h2 : (2:K)≠0) : ∀ j : Fin 30, W (K:=K) j≠0 := by
  intro j
  rw [originalW_eq]
  have h32 : (32:K)≠0 := by
    rw [show (32:K)=(2:K)^5 by norm_num]
    exact pow_ne_zero _ h2
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h32)

theorem actual_physical_V_scale (u i : K) (x y : Fin 4 → K) (h2 : (2:K)≠0) (hy : y 3+2≠0) :
    physicalV x y = scaleRowsCols (originalV u i x y) rowscale W := by
  ext r j
  unfold physicalV scaleRowsCols rowscale
  rw [actual_source_all_four_rows_scale x y (activeG r) _ _ _ h2 hy,originalV_active,originalW_eq]

-- The source Fixed.eval evaluates the same six coefficient lanes at us=[1,u,u²,i,iu,iu²].
-- The physical source first replaces each fixed basis coefficient B[j,k,l] by B[j,k,l]*cs[k]/W[j].
noncomputable def evalBasis (B : Fin 30 → Fin 24 → Fin 6 → K) (us : Fin 6 → K) : Matrix (Fin 30) (Fin 24) K :=
  fun j k => ∑ l, B j k l * us l

noncomputable def physicalEvalBasis (B : Fin 30 → Fin 24 → Fin 6 → K) (us : Fin 6 → K) : Matrix (Fin 30) (Fin 24) K :=
  fun j k => ∑ l, (B j k l * cs k / W j) * us l

theorem actual_evalBasis_scale (B : Fin 30 → Fin 24 → Fin 6 → K) (us : Fin 6 → K) :
    physicalEvalBasis B us = scaleFixedBasis (evalBasis B us) W keep := by
  ext j k
  unfold physicalEvalBasis scaleFixedBasis evalBasis
  rw [show W j = W j from rfl, show cs k = W (keep k) from by
    unfold cs W
    rw [tag1_production_scale_exact]]
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [div_eq_mul_inv]
  ac_rfl

theorem tag1_actual_production_project (u i : K) (x y : Fin 4 → K)
    (B : Fin 30 → Fin 24 → Fin 6 → K) (us : Fin 6 → K)
    (h2 : (2:K)≠0) (hy : y 3+2≠0) (r : Fin 18) (k : Fin 24) :
    (physicalV x y * physicalEvalBasis B us) r k =
      rowscale r * (originalV u i x y * evalBasis B us) r k * cs k := by
  rw [actual_physical_V_scale u i x y h2 hy,actual_evalBasis_scale]
  rw [scaled_product_entries _ _ _ _ _ (originalW_ne_zero h2)]
  congr 1
  unfold cs W
  rw [tag1_production_scale_exact]

#print axioms originalV_source_chart
#print axioms originalV_active
#print axioms actual_physical_V_scale
#print axioms actual_evalBasis_scale
#print axioms tag1_actual_production_project
end RR1296D3Tag1ActualProjection
